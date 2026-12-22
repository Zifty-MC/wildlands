import asyncio
import contextlib
import json
import logging
import math
import os
import random
import re
import secrets
import sqlite3
import time
import unicodedata
from collections import defaultdict, deque
from pathlib import Path

from aiohttp import WSMsgType, web
from argon2 import PasswordHasher
from argon2.exceptions import VerifyMismatchError

ROOT = Path(__file__).parent
WORLD_SIZE = 8192
CELL = 64
VIEW = 850
SPEED = 150
SPRINT_MULTIPLIER = 1.5
REACH = 92
TICK = 0.1
BUILD_COSTS = {"wall": 5, "door": 6, "floor": 3, "roof": 4, "chest": 8,
               "bench": 12, "furnace": 15, "cooking": 12, "spikes": 8, "turret": 20, "reinforced": 15,
               "pit": 10, "hopper": 12, "stash": 0}
SOLID_PIECES = ("wall", "door", "chest", "stash", "bench", "furnace", "cooking", "turret", "reinforced")
STORAGE_PIECES = ("chest", "stash")
STASH_RANGE = 8
MATERIALS = ("copper", "iron", "gold", "diamond", "pyroite", "wildite")
ANIMALS = {"pig": (60, "raw_pork"), "cow": (85, "raw_beef"), "chicken": (40, "raw_chicken")}
MEALS = {"pork_meal": ("raw_pork", "strength"), "beef_meal": ("raw_beef", "strength"),
         "chicken_meal": ("raw_chicken", "speed")}
GEAR = tuple(f"{material}_{slot}" for material in MATERIALS for slot in ("pick", "sword", "armor"))
ITEMS = (("wood", "berries", "wild_trim", "recovery") + tuple(MEALS) +
         tuple(meat for _, meat in ANIMALS.values()) +
         tuple(material + suffix for material in MATERIALS for suffix in ("_ore", "_ingot")) + GEAR +
         ("portal_staff",))
DROP_LIFETIME = 600
PIT_HOLD = 3
PORTAL_DURATION = 120
PORTAL_MAX_RADIUS = 8
LOOP_DURATION = 5
BUFF_MULTIPLIER = 1.25
ENTRANCES = {(x, y) for x in range(8, WORLD_SIZE // CELL, 16)
             for y in range(8, WORLD_SIZE // CELL, 16)}
CAVE_EXIT = (8, 8)
CAVE_DOWN = (24, 24)
CAVE_LEVELS = ("cave", "deep", "deep2")
CAVE_NAMES = {"cave": "Cave level 1", "deep": "Deep cave", "deep2": "Deep cave level 2"}
BOSS_STATS = {"cave": (250, 15), "deep": (400, 22), "deep2": (650, 32)}
BOSS_HOME = (32 * CELL + CELL / 2, 32 * CELL + CELL / 2)
CAVE_MOB_STATS = {"cave": (60, 8, 50), "deep": (85, 12, 60), "deep2": (110, 16, 70)}
EXTRA_CAVE_ENTRANCES = 64
MOB_SPAWN_INTERVAL = 5
MOB_NEARBY_LIMIT = 3
MOB_ZONE_LIMIT = 36
CHAT_FILTER = re.compile(r"(?<!\w)(?:fucking|fucker|fuck|shit|bitch|bastard|asshole|dick|damn)(?!\w)", re.IGNORECASE)
log = logging.getLogger("wildlands")
password_hasher = PasswordHasher()
DUMMY_PASSWORD_HASH = password_hasher.hash("wildlands-invalid-account")


class Database:
    def __init__(self, path):
        self.postgres = isinstance(path, str) and path.startswith(("postgres://", "postgresql://"))
        if self.postgres:
            import psycopg
            self.connection = psycopg.connect(path)
        else:
            self.connection = sqlite3.connect(path)

    def execute(self, query, params=()):
        if self.postgres:
            query = query.replace("?", "%s")
        return self.connection.execute(query, params)

    def commit(self):
        self.connection.commit()

    def close(self):
        self.connection.close()


def tree_at(gx, gy):
    if not (0 <= gx < WORLD_SIZE // CELL and 0 <= gy < WORLD_SIZE // CELL):
        return False
    if (gx, gy) in ENTRANCES:
        return False
    value = (gx * 73856093 ^ gy * 19349663 ^ 83492791) & 0xFFFFFFFF
    return value % 11 < 3


def center(gx, gy):
    return gx * CELL + CELL / 2, gy * CELL + CELL / 2


def distance(x, y, obj):
    return math.hypot(x - obj["x"], y - obj["y"])


def number(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def ore_at(gx, gy, zone="cave"):
    if not (0 <= gx < WORLD_SIZE // CELL and 0 <= gy < WORLD_SIZE // CELL):
        return None
    if zone not in CAVE_LEVELS or (gx, gy) in (CAVE_EXIT, CAVE_DOWN):
        return None
    if zone == "cave" and (gx, gy) in ((10, 8), (8, 10), (10, 10)):
        return "copper"
    value = ((gx + 1) * 2654435761 ^ (gy + 1) * 2246822519) & 0xFFFFFFFF
    value = ((value ^ (value >> 16)) * 3266489917) & 0xFFFFFFFF
    value ^= value >> 16
    if value % 100 >= 15:
        return None
    roll = (value // 100) % 100
    tiers = {
        "cave": ((65, "copper"), (100, "iron")),
        "deep": ((45, "gold"), (80, "diamond"), (100, "pyroite")),
        "deep2": ((99, "pyroite"), (100, "wildite")),
    }
    for limit, material in tiers[zone]:
        if roll < limit:
            return material


class World:
    def __init__(self, path):
        self.db = Database(path)
        for statement in """
            CREATE TABLE IF NOT EXISTS players (
                token TEXT PRIMARY KEY, name TEXT NOT NULL, x REAL NOT NULL, y REAL NOT NULL,
                hp REAL NOT NULL, hunger REAL NOT NULL, wood INTEGER NOT NULL,
                berries INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS walls (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, hp INTEGER NOT NULL,
                PRIMARY KEY (gx, gy)
            );
            CREATE TABLE IF NOT EXISTS trees (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, hp INTEGER NOT NULL,
                PRIMARY KEY (gx, gy)
            );
            CREATE TABLE IF NOT EXISTS accounts (
                username TEXT PRIMARY KEY, password_hash TEXT NOT NULL,
                player_token TEXT NOT NULL UNIQUE
            );
            CREATE TABLE IF NOT EXISTS friendships (
                first_token TEXT NOT NULL, second_token TEXT NOT NULL,
                PRIMARY KEY (first_token, second_token)
            );
            CREATE TABLE IF NOT EXISTS friend_requests (
                sender TEXT NOT NULL, recipient TEXT NOT NULL, PRIMARY KEY (sender, recipient)
            );
            CREATE TABLE IF NOT EXISTS guilds (
                id TEXT PRIMARY KEY, name TEXT NOT NULL, leader TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS guild_members (
                player_token TEXT PRIMARY KEY, guild_id TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS guild_invites (
                guild_id TEXT NOT NULL, player_token TEXT NOT NULL, PRIMARY KEY (guild_id, player_token)
            );
            CREATE TABLE IF NOT EXISTS extra_cave_entrances (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, PRIMARY KEY (gx, gy)
            );
            CREATE TABLE IF NOT EXISTS animals (
                id INTEGER PRIMARY KEY, hp REAL NOT NULL, x REAL NOT NULL, y REAL NOT NULL,
                respawn_at DOUBLE PRECISION NOT NULL
            );
            CREATE TABLE IF NOT EXISTS structures (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, kind TEXT NOT NULL,
                hp INTEGER NOT NULL, opened INTEGER NOT NULL DEFAULT 0,
                wood INTEGER NOT NULL DEFAULT 0, berries INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY (gx, gy, kind)
            );
            CREATE TABLE IF NOT EXISTS player_progress (token TEXT PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS structure_owners (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, kind TEXT NOT NULL, owner TEXT NOT NULL,
                PRIMARY KEY (gx, gy, kind)
            );
            CREATE TABLE IF NOT EXISTS chest_items (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, item TEXT NOT NULL, amount INTEGER NOT NULL,
                PRIMARY KEY (gx, gy, item)
            );
            CREATE TABLE IF NOT EXISTS ground_drops (
                id TEXT PRIMARY KEY, zone TEXT NOT NULL, x REAL NOT NULL, y REAL NOT NULL,
                items TEXT NOT NULL, expires_at DOUBLE PRECISION NOT NULL
            );
            CREATE TABLE IF NOT EXISTS god_weapons (
                name TEXT PRIMARY KEY, location TEXT NOT NULL, reference TEXT NOT NULL, last_holder TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS veins (
                gx INTEGER NOT NULL, gy INTEGER NOT NULL, hp INTEGER NOT NULL, respawn_at DOUBLE PRECISION NOT NULL,
                PRIMARY KEY (gx, gy)
            );
            CREATE TABLE IF NOT EXISTS deep_veins (
                zone TEXT NOT NULL, gx INTEGER NOT NULL, gy INTEGER NOT NULL, hp INTEGER NOT NULL,
                respawn_at DOUBLE PRECISION NOT NULL, PRIMARY KEY (zone, gx, gy)
            );
            CREATE TABLE IF NOT EXISTS boss (
                id INTEGER PRIMARY KEY, hp REAL NOT NULL, x REAL NOT NULL, y REAL NOT NULL,
                respawn_at DOUBLE PRECISION NOT NULL
            );
        """.split(";"):
            if statement.strip():
                self.db.execute(statement)
        self.db.commit()
        self.players = {}
        for token, name, x, y, hp, hunger, wood, berries in self.db.execute("SELECT * FROM players"):
            self.players[token] = self.make_player(token, name, x, y, hp, hunger, wood, berries)
        for token, data in self.db.execute("SELECT token, data FROM player_progress"):
            if token in self.players:
                self.players[token].update(json.loads(data))
        self.walls = {(x, y): hp for x, y, hp in self.db.execute("SELECT gx, gy, hp FROM walls")}
        self.structures = {
            (x, y, kind): {"hp": hp, "opened": bool(opened), "wood": wood, "berries": berries}
            for x, y, kind, hp, opened, wood, berries in
            self.db.execute("SELECT gx, gy, kind, hp, opened, wood, berries FROM structures")
        }
        self.trees = {(x, y): hp for x, y, hp in self.db.execute("SELECT gx, gy, hp FROM trees")}
        self.entrances = set(ENTRANCES)
        self.entrances.update(self.db.execute("SELECT gx, gy FROM extra_cave_entrances"))
        self.add_cave_entrances()
        self.owners = {(x, y, kind): owner for x, y, kind, owner in
                       self.db.execute("SELECT gx, gy, kind, owner FROM structure_owners")}
        self.stashes = {owner: (x, y) for (x, y, kind), owner in self.owners.items() if kind == "stash"}
        self.chest_items = defaultdict(dict)
        for x, y, item, amount in self.db.execute("SELECT gx, gy, item, amount FROM chest_items"):
            self.chest_items[(x, y)][item] = amount
        row = self.db.execute("SELECT location, reference, last_holder FROM god_weapons WHERE name = ?",
                              ("portal_staff",)).fetchone()
        self.portal_staff = ({"location": row[0], "reference": row[1], "last_holder": row[2]} if row else None)
        if self.portal_staff and self.portal_staff["location"] == "drop":
            saved_drop = self.db.execute("SELECT expires_at FROM ground_drops WHERE id = ?",
                                         (self.portal_staff["reference"],)).fetchone()
            if saved_drop is None:
                raise RuntimeError("The Portal Staff refers to a missing item bag.")
            if saved_drop[0] <= time.time():
                self.move_staff("player", self.portal_staff["last_holder"])
        self.db.execute("DELETE FROM ground_drops WHERE expires_at <= ?", (time.time(),))
        self.drops = {drop_id: {"id": drop_id, "zone": zone, "x": x, "y": y,
                                "items": json.loads(items), "expires_at": expires_at}
                      for drop_id, zone, x, y, items, expires_at in
                      self.db.execute("SELECT id, zone, x, y, items, expires_at FROM ground_drops")}
        self.db.commit()
        self.next_loot_tick = 0
        self.portal = None
        self.loop = None
        saved_animals = {row[0]: row[1:] for row in self.db.execute("SELECT id, hp, x, y, respawn_at FROM animals")}
        self.animals = {}
        animal_types = tuple(ANIMALS)
        grid_size = WORLD_SIZE // CELL // 8
        for gx in range(grid_size):
            for gy in range(grid_size):
                animal_id = gx * grid_size + gy
                species = animal_types[animal_id % len(animal_types)]
                home = center(gx * 8 + 4, gy * 8 + 4)
                row = saved_animals.get(animal_id)
                hp, x, y, respawn_at = row if row else (ANIMALS[species][0], *home, 0)
                if hp > 0 and self.blocked(x, y):
                    x, y = self.spawn()
                self.animals[animal_id] = {"id": animal_id, "species": species, "hp": hp, "x": x, "y": y,
                                           "home": home, "respawn_at": respawn_at,
                                           "dx": 0, "dy": 0, "next_turn": 0}
        self.veins = {(x, y): (hp, respawn) for x, y, hp, respawn in
                      self.db.execute("SELECT gx, gy, hp, respawn_at FROM veins")}
        self.deep_veins = {(zone, x, y): (hp, respawn) for zone, x, y, hp, respawn in
                           self.db.execute("SELECT zone, gx, gy, hp, respawn_at FROM deep_veins")}
        rows = {row[0]: row[1:] for row in self.db.execute("SELECT id, hp, x, y, respawn_at FROM boss")}
        self.bosses = {}
        for index, zone in enumerate(CAVE_LEVELS, 1):
            row = rows.get(index)
            self.bosses[zone] = {"hp": row[0], "x": row[1], "y": row[2], "respawn_at": row[3]} if row else {
                "hp": BOSS_STATS[zone][0], "x": BOSS_HOME[0], "y": BOSS_HOME[1], "respawn_at": 0}
        self.boss = self.bosses["cave"]
        self.boss_attacks = {zone: 0 for zone in CAVE_LEVELS}
        self.mobs = {}
        self.next_mob_id = 1
        self.mob_spawn_times = {}
        self.defense_cooldowns = {}
        self.defense_shots = {}
        accounts = list(self.db.execute("SELECT username, player_token FROM accounts"))
        self.account_tokens = {token for _, token in accounts}
        used_names = {username.lower() for username, _ in accounts}
        used_names.update(p["name"].lower() for token, p in self.players.items() if token in self.account_tokens)
        unnamed = []
        for token, player in self.players.items():
            if token in self.account_tokens:
                continue
            match = re.fullmatch(r"guest([0-9]+)", player["name"], re.IGNORECASE)
            name = "Guest" + match.group(1) if match else ""
            if name and name.lower() not in used_names:
                used_names.add(name.lower())
                if player["name"] != name:
                    player["name"] = name
                    self.db.execute("UPDATE players SET name = ? WHERE token = ?", (name, token))
            else:
                unnamed.append(player)
        next_number = 1
        for player in unnamed:
            while f"guest{next_number}" in used_names:
                next_number += 1
            name = f"Guest{next_number}"
            used_names.add(name.lower())
            player["name"] = name
            self.db.execute("UPDATE players SET name = ? WHERE token = ?", (name, player["token"]))
        self.db.commit()
        self.sessions = {}
        self.auth_attempts = defaultdict(deque)
        self.friendships = {tuple(sorted(row)) for row in self.db.execute("SELECT first_token, second_token FROM friendships")}
        self.friend_requests = set(self.db.execute("SELECT sender, recipient FROM friend_requests"))
        self.guilds = {guild_id: {"name": name, "leader": leader}
                       for guild_id, name, leader in self.db.execute("SELECT id, name, leader FROM guilds")}
        self.guild_members = {token: guild_id for token, guild_id in
                              self.db.execute("SELECT player_token, guild_id FROM guild_members")}
        self.guild_invites = set(self.db.execute("SELECT guild_id, player_token FROM guild_invites"))
        self.teleport_requests = {}
        self.chat_times = defaultdict(deque)

    @staticmethod
    def make_player(token, name, x, y, hp=100, hunger=100, wood=0, berries=0):
        return {"token": token, "public_id": secrets.token_urlsafe(8), "name": name, "x": x, "y": y, "hp": hp,
                "hunger": hunger, "wood": wood, "berries": berries,
                "zone": "surface", "return_pos": list(center(*CAVE_EXIT)),
                "inventory": {}, "equipment": {"pick": "", "sword": "", "armor": ""},
                "protected": {"pick": False, "sword": False, "armor": False},
                "buffs": {"strength": 0, "speed": 0},
                "ws": None, "dx": 0, "dy": 0, "sprinting": False, "last_action": 0, "teleport_seq": 0,
                "swing_seq": 0, "swing": None, "trapped_until": 0, "pit_immunity_until": 0,
                "last_drop": 0, "last_portal": 0}

    def spawn(self):
        for _ in range(500):
            x = random.uniform(400, WORLD_SIZE - 400)
            y = random.uniform(400, WORLD_SIZE - 400)
            if not self.blocked(x, y):
                return x, y
        raise RuntimeError("Could not find an open spawn point")

    def add_cave_entrances(self):
        extra_count = len(self.entrances - ENTRANCES)
        if extra_count >= EXTRA_CAVE_ENTRANCES:
            return
        rng = random.Random()
        occupied = set(self.walls) | {(gx, gy) for gx, gy, _ in self.structures}
        surface_players = [p for p in self.players.values() if p["zone"] == "surface"]
        for _ in range(20000):
            if extra_count >= EXTRA_CAVE_ENTRANCES:
                break
            gx = rng.randrange(3, WORLD_SIZE // CELL - 3)
            gy = rng.randrange(3, WORLD_SIZE // CELL - 3)
            if (tree_at(gx, gy) or any(abs(gx - x) < 4 and abs(gy - y) < 4 for x, y in self.entrances)
                    or any((gx + dx, gy + dy) in occupied for dx in (-1, 0, 1) for dy in (-1, 0, 1))):
                continue
            x, y = center(gx, gy)
            if any(math.hypot(p["x"] - x, p["y"] - y) < CELL * 2 for p in surface_players):
                continue
            self.db.execute("INSERT INTO extra_cave_entrances VALUES (?, ?)", (gx, gy))
            self.entrances.add((gx, gy))
            extra_count += 1
        self.db.commit()
        if extra_count < EXTRA_CAVE_ENTRANCES:
            log.warning("Could only place %s of %s extra cave entrances without disturbing the world.",
                        extra_count, EXTRA_CAVE_ENTRANCES)

    def join(self, token, name=""):
        if token:
            player = self.players.get(token)
            if not player or token in self.account_tokens:
                raise ValueError("This saved survivor was not found on this server.")
            if player["ws"] is not None:
                raise ValueError("This survivor is already connected.")
            return player
        used_names = {p["name"].lower() for p in self.players.values()}
        used_names.update(username.lower() for username, in self.db.execute("SELECT username FROM accounts"))
        number = 1
        while f"guest{number}" in used_names:
            number += 1
        return self.create_player(f"Guest{number}")

    def create_player(self, name):
        token = secrets.token_urlsafe(24)
        x, y = self.spawn()
        player = self.make_player(token, name, x, y)
        player["inventory"]["recovery"] = 1
        self.players[token] = player
        self.save_player(player)
        self.db.commit()
        return player

    def save_player(self, p):
        self.db.execute("""INSERT INTO players VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                        ON CONFLICT (token) DO UPDATE SET name=excluded.name, x=excluded.x,
                        y=excluded.y, hp=excluded.hp, hunger=excluded.hunger,
                        wood=excluded.wood, berries=excluded.berries""",
                        (p["token"], p["name"], p["x"], p["y"], p["hp"],
                         p["hunger"], p["wood"], p["berries"]))
        progress = {key: p[key] for key in ("zone", "return_pos", "inventory", "equipment", "protected", "buffs")}
        self.db.execute("""INSERT INTO player_progress VALUES (?, ?)
                        ON CONFLICT (token) DO UPDATE SET data=excluded.data""",
                        (p["token"], json.dumps(progress)))

    def register(self, username, password_hash):
        if re.fullmatch(r"guest[0-9]+", username, re.IGNORECASE):
            raise ValueError("Names like Guest123 are reserved for guests.")
        if self.db.execute("SELECT 1 FROM accounts WHERE username = ?", (username.lower(),)).fetchone():
            raise ValueError("That username is already taken.")
        player = self.create_player(username)
        self.db.execute("INSERT INTO accounts VALUES (?, ?, ?)", (username.lower(), password_hash, player["token"]))
        self.db.commit()
        self.account_tokens.add(player["token"])
        return player

    def account(self, username):
        return self.db.execute(
            "SELECT password_hash, player_token FROM accounts WHERE username = ?", (username.lower(),)
        ).fetchone()

    @staticmethod
    def online(p):
        return p["ws"] is not None and not p["ws"].closed

    def same_guild(self, first, second):
        guild_id = self.guild_members.get(first)
        return guild_id is not None and guild_id == self.guild_members.get(second)

    def guild_state(self, p):
        token = p["token"]
        if token not in self.account_tokens:
            return None
        guild_id = self.guild_members.get(token)
        invites = sorted((self.guilds[guild]["name"] for guild, invited in self.guild_invites
                          if invited == token), key=str.lower)
        if guild_id is None:
            return {"name": None, "invites": invites}
        guild = self.guilds[guild_id]
        members = [{"name": self.players[member]["name"], "online": self.online(self.players[member])}
                   for member, group in self.guild_members.items() if group == guild_id]
        pending = sorted((self.players[invited]["name"] for group, invited in self.guild_invites
                          if group == guild_id), key=str.lower)
        return {"name": guild["name"], "leader": self.players[guild["leader"]]["name"],
                "isLeader": guild["leader"] == token, "members": sorted(members, key=lambda member: member["name"].lower()),
                "pending": pending if guild["leader"] == token else [], "invites": invites}

    def guild_action(self, p, msg):
        def notice(text):
            return {"type": "notice", "message": text}

        token, kind = p["token"], msg.get("type")
        if token not in self.account_tokens:
            return notice("Log in to use guilds.")
        guild_id = self.guild_members.get(token)
        if kind == "guild_create":
            name = msg.get("name")
            if guild_id is not None:
                return notice("Leave your current guild first.")
            if (not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]{2,16}", name)
                    or CHAT_FILTER.search(name.replace("_", " ").replace("-", " "))):
                return notice("Choose a guild name of 2–16 letters, numbers, underscores, or hyphens without profanity.")
            new_id = name.lower()
            if new_id in self.guilds:
                return notice("That guild name is already taken.")
            self.db.execute("INSERT INTO guilds VALUES (?, ?, ?)", (new_id, name, token))
            self.db.execute("INSERT INTO guild_members VALUES (?, ?)", (token, new_id))
            self.db.execute("DELETE FROM guild_invites WHERE player_token = ?", (token,))
            self.db.commit()
            self.guilds[new_id] = {"name": name, "leader": token}
            self.guild_members[token] = new_id
            self.guild_invites = {(group, invited) for group, invited in self.guild_invites if invited != token}
            return notice(f"Guild {name} created.")
        if kind in ("guild_accept", "guild_decline"):
            name = msg.get("name")
            if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]{2,16}", name):
                return notice("Choose a valid guild invitation.")
            invite = (name.lower(), token)
            if invite not in self.guild_invites:
                return notice("That guild invitation is no longer available.")
            if kind == "guild_accept":
                if guild_id is not None:
                    return notice("Leave your current guild first.")
                self.db.execute("INSERT INTO guild_members VALUES (?, ?)", (token, invite[0]))
                self.db.execute("DELETE FROM guild_invites WHERE player_token = ?", (token,))
                self.db.commit()
                self.guild_members[token] = invite[0]
                self.guild_invites = {(group, invited) for group, invited in self.guild_invites if invited != token}
                return notice(f"You joined {self.guilds[invite[0]]['name']}.")
            self.db.execute("DELETE FROM guild_invites WHERE guild_id = ? AND player_token = ?", invite)
            self.db.commit()
            self.guild_invites.remove(invite)
            return notice("Guild invitation declined.")
        if guild_id is None:
            return notice("Join a guild first.")
        guild = self.guilds[guild_id]
        if kind == "guild_leave":
            if guild["leader"] == token:
                return notice("Transfer leadership or disband the guild first.")
            self.db.execute("DELETE FROM guild_members WHERE player_token = ?", (token,))
            self.db.commit()
            del self.guild_members[token]
            return notice("You left the guild.")
        if guild["leader"] != token:
            return notice("Only the guild leader can do that.")
        if kind == "guild_disband":
            self.db.execute("DELETE FROM guild_invites WHERE guild_id = ?", (guild_id,))
            self.db.execute("DELETE FROM guild_members WHERE guild_id = ?", (guild_id,))
            self.db.execute("DELETE FROM guilds WHERE id = ?", (guild_id,))
            self.db.commit()
            self.guild_invites = {(group, invited) for group, invited in self.guild_invites if group != guild_id}
            self.guild_members = {member: group for member, group in self.guild_members.items() if group != guild_id}
            del self.guilds[guild_id]
            return notice("Guild disbanded.")
        name = msg.get("name")
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]{2,16}", name):
            return notice("Enter a valid account username.")
        account = self.account(name)
        if not account or account[1] == token:
            return notice("Choose another existing account.")
        other = account[1]
        if kind == "guild_invite":
            if other in self.guild_members:
                return notice("That player is already in a guild.")
            if (guild_id, other) in self.guild_invites:
                return notice("That player already has an invitation.")
            if (sum(group == guild_id for group, _ in self.guild_invites) >= 20
                    or sum(invited == other for _, invited in self.guild_invites) >= 20):
                return notice("Too many pending guild invitations.")
            self.db.execute("INSERT INTO guild_invites VALUES (?, ?)", (guild_id, other))
            self.db.commit()
            self.guild_invites.add((guild_id, other))
            return notice(f"Guild invitation sent to {self.players[other]['name']}.")
        if kind == "guild_cancel":
            if (guild_id, other) not in self.guild_invites:
                return notice("That invitation is no longer available.")
            self.db.execute("DELETE FROM guild_invites WHERE guild_id = ? AND player_token = ?", (guild_id, other))
            self.db.commit()
            self.guild_invites.remove((guild_id, other))
            return notice("Guild invitation canceled.")
        if kind not in ("guild_kick", "guild_transfer") or self.guild_members.get(other) != guild_id:
            return notice("Choose another member of your guild.")
        if kind == "guild_kick":
            self.db.execute("DELETE FROM guild_members WHERE player_token = ?", (other,))
            self.db.commit()
            del self.guild_members[other]
            return notice(f"{self.players[other]['name']} was removed from the guild.")
        self.db.execute("UPDATE guilds SET leader = ? WHERE id = ?", (other, guild_id))
        self.db.commit()
        guild["leader"] = other
        return notice(f"{self.players[other]['name']} is now guild leader.")

    def social_state(self, p):
        if p["token"] not in self.account_tokens:
            return None
        token = p["token"]
        now = time.monotonic()
        self.teleport_requests = {pair: expiry for pair, expiry in self.teleport_requests.items() if expiry > now}
        friends = []
        for pair in self.friendships:
            if token in pair:
                friend = self.players[pair[1] if pair[0] == token else pair[0]]
                friends.append({"name": friend["name"], "online": self.online(friend)})
        def names(pairs, incoming):
            return sorted(self.players[a if incoming else b]["name"] for a, b in pairs
                          if (b if incoming else a) == token)
        return {"friends": sorted(friends, key=lambda friend: friend["name"].lower()),
                "incoming": names(self.friend_requests, True), "outgoing": names(self.friend_requests, False),
                "teleportIncoming": names(self.teleport_requests, True),
                "teleportOutgoing": names(self.teleport_requests, False)}

    def social_action(self, p, msg, now):
        def notice(text):
            return {"type": "notice", "message": text}
        if p["token"] not in self.account_tokens:
            return notice("Log in to use friends and teleport requests.")
        name = msg.get("name")
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]{2,16}", name):
            return notice("Enter a valid account username.")
        account = self.account(name)
        if not account or account[1] == p["token"]:
            return notice("Choose another existing account.")
        other = self.players[account[1]]
        me, them = p["token"], other["token"]
        pair = tuple(sorted((me, them)))
        kind = msg.get("type")
        if kind == "friend_request":
            if pair in self.friendships:
                return notice("You are already friends.")
            if (them, me) in self.friend_requests:
                return notice("This player already sent you a request. Accept it instead.")
            if (me, them) in self.friend_requests:
                return notice("Friend request already sent.")
            if sum(sender == me for sender, _ in self.friend_requests) >= 20:
                return notice("You have too many pending friend requests.")
            self.db.execute("INSERT INTO friend_requests VALUES (?, ?)", (me, them))
            self.friend_requests.add((me, them))
            self.db.commit()
            return notice(f"Friend request sent to {other['name']}.")
        if kind in ("friend_accept", "friend_decline", "friend_cancel"):
            request = (me, them) if kind == "friend_cancel" else (them, me)
            if request not in self.friend_requests:
                return notice("That friend request is no longer available.")
            if kind == "friend_accept":
                self.db.execute("INSERT INTO friendships VALUES (?, ?)", pair)
                self.friendships.add(pair)
            self.db.execute("DELETE FROM friend_requests WHERE sender = ? AND recipient = ?", request)
            self.friend_requests.remove(request)
            self.db.commit()
            return notice("Friend request accepted." if kind == "friend_accept" else "Friend request removed.")
        if kind == "friend_remove":
            if pair not in self.friendships:
                return notice("You are not friends.")
            self.db.execute("DELETE FROM friendships WHERE first_token = ? AND second_token = ?", pair)
            self.db.commit()
            self.friendships.remove(pair)
            self.teleport_requests.pop((me, them), None)
            self.teleport_requests.pop((them, me), None)
            return notice(f"Removed {other['name']} from your friends.")
        if pair not in self.friendships:
            return notice("You must be friends to request a teleport.")
        self.teleport_requests = {key: expiry for key, expiry in self.teleport_requests.items() if expiry > now}
        if kind == "teleport_request":
            if not self.online(p) or not self.online(other) or p["hp"] <= 0 or other["hp"] <= 0:
                return notice("Both players must be online and alive.")
            if (me, them) in self.teleport_requests:
                return notice("Teleport request already sent.")
            if sum(sender == me for sender, _ in self.teleport_requests) >= 5:
                return notice("You have too many pending teleport requests.")
            self.teleport_requests[(me, them)] = now + 60
            return notice(f"Teleport request sent to {other['name']}.")
        request = (me, them) if kind == "teleport_cancel" else (them, me)
        if request not in self.teleport_requests:
            return notice("That teleport request has expired or is no longer available.")
        if kind in ("teleport_decline", "teleport_cancel"):
            del self.teleport_requests[request]
            return notice("Teleport request removed.")
        if kind != "teleport_accept":
            return notice("Invalid social action.")
        if not self.online(p) or not self.online(other) or p["hp"] <= 0 or other["hp"] <= 0:
            del self.teleport_requests[request]
            return notice("Both players must be online and alive.")
        if self.is_trapped(other, now):
            return notice("The requester cannot teleport while trapped.")
        offsets = [(dx * radius, dy * radius) for radius in (64, 128, 192)
                   for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, 1), (1, -1), (-1, -1))]
        destination = next(((p["x"] + dx, p["y"] + dy) for dx, dy in offsets
                            if not self.blocked(p["x"] + dx, p["y"] + dy, p["zone"])
                            and all(q["zone"] != p["zone"] or q["hp"] <= 0
                                    or math.hypot(q["x"] - p["x"] - dx, q["y"] - p["y"] - dy) >= 28
                                    for q in self.players.values())), None)
        if destination is None:
            return notice("No open space near you. Move somewhere clear and try again.")
        if other["zone"] == "surface" and p["zone"] != "surface":
            other["return_pos"] = [other["x"], other["y"]]
        other["x"], other["y"] = destination
        other["zone"] = p["zone"]
        other["dx"] = other["dy"] = 0
        other["sprinting"] = False
        other["swing"] = None
        other["teleport_seq"] += 1
        del self.teleport_requests[request]
        self.save_player(other)
        self.db.commit()
        return notice(f"{other['name']} teleported to you.")

    def chat_message(self, p, text, now):
        if not isinstance(text, str) or len(text) > 200:
            return {"type": "notice", "message": "Chat messages must be 1–200 characters."}
        text = unicodedata.normalize("NFKC", text)
        text = "".join(c for c in text if not unicodedata.category(c).startswith("C") or c.isspace())
        text = " ".join(text.split())
        if not text or len(text) > 200:
            return {"type": "notice", "message": "Chat messages must be 1–200 characters."}
        recent = self.chat_times[p["token"]]
        while recent and recent[0] <= now - 5:
            recent.popleft()
        if len(recent) >= 3:
            return {"type": "notice", "message": "Please wait before sending more chat messages."}
        recent.append(now)
        return {"type": "chat", "name": p["name"],
                "text": CHAT_FILTER.sub(lambda match: "*" * len(match.group()), text)}

    def allow_auth(self, address):
        now = time.monotonic()
        for key in list(self.auth_attempts):
            if self.auth_attempts[key] and self.auth_attempts[key][-1] <= now - 60:
                del self.auth_attempts[key]
        attempts = self.auth_attempts[address]
        while attempts and attempts[0] <= now - 60:
            attempts.popleft()
        if len(attempts) >= 20:
            return False
        attempts.append(now)
        return True

    def save(self):
        for p in self.players.values():
            self.save_player(p)
        for zone in CAVE_LEVELS:
            self.save_boss(zone)
        self.db.commit()

    def save_boss(self, zone="cave"):
        b = self.bosses[zone]
        self.db.execute("""INSERT INTO boss VALUES (?, ?, ?, ?, ?)
                        ON CONFLICT (id) DO UPDATE SET hp=excluded.hp, x=excluded.x,
                        y=excluded.y, respawn_at=excluded.respawn_at""",
                        (CAVE_LEVELS.index(zone) + 1, b["hp"], b["x"], b["y"], b["respawn_at"]))

    def save_structure(self, key):
        piece = self.structures[key]
        self.db.execute("""INSERT INTO structures VALUES (?, ?, ?, ?, ?, ?, ?)
                        ON CONFLICT (gx, gy, kind) DO UPDATE SET hp=excluded.hp,
                        opened=excluded.opened, wood=excluded.wood, berries=excluded.berries""",
                        (*key, piece["hp"], int(piece["opened"]), piece["wood"], piece["berries"]))

    def solid_at(self, gx, gy):
        door = self.structures.get((gx, gy, "door"))
        return ((gx, gy) in self.walls or any((gx, gy, kind) in self.structures
                for kind in ("chest", "stash", "bench", "furnace", "cooking", "turret", "reinforced"))
                or (door is not None and not door["opened"]))

    def blocked(self, x, y, zone="surface"):
        if x < 14 or y < 14 or x > WORLD_SIZE - 14 or y > WORLD_SIZE - 14:
            return True
        if zone in CAVE_LEVELS:
            return False
        gx, gy = int(x // CELL), int(y // CELL)
        for tx in range(gx - 1, gx + 2):
            for ty in range(gy - 1, gy + 2):
                cx, cy = center(tx, ty)
                if self.solid_at(tx, ty) and abs(x - cx) < 43 and abs(y - cy) < 43:
                    return True
                if tree_at(tx, ty) and self.trees.get((tx, ty), 3) > 0 and math.hypot(x - cx, y - cy) < 29:
                    return True
        return False

    def staff_at(self, location, reference):
        return (self.portal_staff is not None and self.portal_staff["location"] == location
                and self.portal_staff["reference"] == reference)

    def move_staff(self, location, reference, last_holder=None):
        if self.portal_staff is None:
            raise RuntimeError("The Portal Staff has not been created.")
        holder = self.portal_staff["last_holder"] if last_holder is None else last_holder
        self.db.execute("UPDATE god_weapons SET location = ?, reference = ?, last_holder = ? WHERE name = ?",
                        (location, reference, holder, "portal_staff"))
        self.portal_staff.update(location=location, reference=reference, last_holder=holder)

    @staticmethod
    def storage_reference(gx, gy):
        return f"{gx},{gy}"

    def is_trapped(self, p, now):
        return (now < p["trapped_until"] or
                (self.loop is not None and self.loop["target"] == p["token"]))

    def finish_loop(self, now):
        if self.loop is None:
            return
        loop, self.loop = self.loop, None
        attacker = self.players[loop["caster"]]
        target = self.players[loop["target"]]
        if target["hp"] > 0 and not self.same_guild(attacker["token"], target["token"]):
            elapsed = max(0, min(LOOP_DURATION, now - loop["started"]))
            self.damage(target, 40 * elapsed / LOOP_DURATION)

    def update_loop(self, now):
        if self.loop is None:
            return
        caster, target = self.players[self.loop["caster"]], self.players[self.loop["target"]]
        if (now - self.loop["started"] >= LOOP_DURATION or caster["ws"] is None or caster["hp"] <= 0
                or target["hp"] <= 0 or caster["zone"] != target["zone"]
                or distance(caster["x"], caster["y"], target) > REACH
                or not self.staff_at("player", caster["token"])
                or self.same_guild(caster["token"], target["token"])):
            self.finish_loop(now)

    def add_drop(self, zone, x, y, items):
        items = {item: amount for item, amount in items.items() if amount > 0}
        if not items:
            return
        drop_id = secrets.token_urlsafe(12)
        drop = {"id": drop_id, "zone": zone, "x": x, "y": y,
                "items": items, "expires_at": time.time() + DROP_LIFETIME}
        self.db.execute("INSERT INTO ground_drops VALUES (?, ?, ?, ?, ?, ?)",
                        (drop_id, drop["zone"], drop["x"], drop["y"], json.dumps(items), drop["expires_at"]))
        self.drops[drop_id] = drop
        return drop_id

    def remove_drop(self, drop_id):
        self.db.execute("DELETE FROM ground_drops WHERE id = ?", (drop_id,))
        del self.drops[drop_id]

    def update_drops(self):
        now = time.time()
        hoppers = {(gx, gy) for gx, gy, kind in self.structures if kind == "hopper"}
        changed = False
        for drop_id, drop in list(self.drops.items()):
            if drop["expires_at"] <= now:
                if self.staff_at("drop", drop_id):
                    self.move_staff("player", self.portal_staff["last_holder"])
                self.remove_drop(drop_id)
                changed = True
                continue
            if drop["zone"] != "surface":
                continue
            gx, gy = int(drop["x"] // CELL), int(drop["y"] // CELL)
            choices = []
            for hx in range(gx - 1, gx + 2):
                for hy in range(gy - 1, gy + 2):
                    if (hx, hy) not in hoppers:
                        continue
                    x, y = center(hx, hy)
                    d = distance(x, y, drop)
                    if d <= CELL:
                        for dx, dy in ((-1, 0), (0, -1), (0, 1), (1, 0)):
                            for kind in STORAGE_PIECES:
                                if (hx + dx, hy + dy, kind) in self.structures:
                                    choices.append((d, hx, hy, hx + dx, hy + dy, kind))
            if not choices:
                continue
            _, _, _, cx, cy, storage_kind = min(choices)
            chest = self.structures[(cx, cy, storage_kind)]
            for item, amount in drop["items"].items():
                if item == "portal_staff":
                    if amount != 1 or not self.staff_at("drop", drop_id):
                        raise RuntimeError("The Portal Staff item bag is inconsistent.")
                    self.move_staff("storage", self.storage_reference(cx, cy))
                elif item in ("wood", "berries"):
                    chest[item] += amount
                else:
                    stored = self.chest_items[(cx, cy)]
                    stored[item] = stored.get(item, 0) + amount
                    self.db.execute("""INSERT INTO chest_items VALUES (?, ?, ?, ?)
                                    ON CONFLICT (gx, gy, item) DO UPDATE SET amount=excluded.amount""",
                                    (cx, cy, item, stored[item]))
            self.save_structure((cx, cy, storage_kind))
            self.remove_drop(drop_id)
            changed = True
        if changed:
            self.db.commit()

    def trigger_pit(self, p, now):
        if p["zone"] != "surface" or p["hp"] <= 0 or now < p["pit_immunity_until"]:
            return False
        gx, gy = int(p["x"] // CELL), int(p["y"] // CELL)
        for tx in range(gx - 1, gx + 2):
            for ty in range(gy - 1, gy + 2):
                key = (tx, ty, "pit")
                owner = self.owners.get(key)
                if (key in self.structures and owner != p["token"] and not self.same_guild(owner, p["token"])
                        and math.hypot(p["x"] - center(tx, ty)[0], p["y"] - center(tx, ty)[1]) <= 24):
                    p["trapped_until"] = now + PIT_HOLD
                    p["pit_immunity_until"] = p["trapped_until"] + 1
                    self.damage(p, 15)
                    return True
        return False

    def damage(self, p, amount, armored=True):
        if p["hp"] <= 0:
            return
        armor = p["equipment"]["armor"]
        if armored and armor in MATERIALS:
            amount *= 1 - (MATERIALS.index(armor) + 1) * 0.1
        p["hp"] = max(0, p["hp"] - amount)
        if p["hp"] == 0:
            items = dict(p["inventory"])
            if self.staff_at("player", p["token"]):
                items["portal_staff"] = 1
            items["wood"], items["berries"] = p["wood"], p["berries"]
            for slot in ("pick", "sword", "armor"):
                if p["equipment"][slot] and not p["protected"][slot]:
                    item = f"{p['equipment'][slot]}_{slot}"
                    items[item] = items.get(item, 0) + 1
            drop_id = self.add_drop(p["zone"], p["x"], p["y"], items)
            if self.staff_at("player", p["token"]):
                if drop_id is None:
                    raise RuntimeError("The Portal Staff could not be dropped.")
                self.move_staff("drop", drop_id)
            p["wood"] = p["berries"] = 0
            p["inventory"].clear()
            p["dx"] = p["dy"] = 0
            p["sprinting"] = False
            p["swing"] = None
            p["trapped_until"] = p["pit_immunity_until"] = 0
            p["buffs"] = {"strength": 0, "speed": 0}
            for slot in ("pick", "sword", "armor"):
                if p["protected"][slot] and p["equipment"][slot]:
                    p["protected"][slot] = False
                else:
                    p["equipment"][slot] = ""
                    p["protected"][slot] = False
            self.save_player(p)
            self.db.commit()

    def step(self, dt):
        now = time.time()
        clock = time.monotonic()
        self.update_loop(clock)
        if self.portal is not None and clock >= self.portal["expires"]:
            self.portal = None
        for p in self.players.values():
            if p["ws"] is None or p["hp"] <= 0:
                continue
            speed = SPEED * (BUFF_MULTIPLIER if p["buffs"]["speed"] > now else 1)
            if p["sprinting"]:
                speed *= SPRINT_MULTIPLIER
            if not self.is_trapped(p, clock) and not self.trigger_pit(p, clock):
                steps = max(1, math.ceil(speed * dt / 20))
                for _ in range(steps):
                    x = p["x"] + p["dx"] * speed * dt / steps
                    y = p["y"] + p["dy"] * speed * dt / steps
                    if not self.blocked(x, p["y"], p["zone"]):
                        p["x"] = x
                    if not self.blocked(p["x"], y, p["zone"]):
                        p["y"] = y
                    if self.trigger_pit(p, clock):
                        break
            p["hunger"] = max(0, p["hunger"] - dt * 0.08)
            if p["hunger"] == 0:
                self.damage(p, dt * 2, armored=False)
        self.update_boss(dt)
        self.update_cave_mobs(dt)
        self.update_defenses()
        self.update_animals(dt)
        if clock >= self.next_loot_tick:
            self.update_drops()
            self.next_loot_tick = clock + 1

    def save_animal(self, animal):
        self.db.execute("""INSERT INTO animals VALUES (?, ?, ?, ?, ?)
                        ON CONFLICT (id) DO UPDATE SET hp=excluded.hp, x=excluded.x, y=excluded.y,
                        respawn_at=excluded.respawn_at""",
                        (animal["id"], animal["hp"], animal["x"], animal["y"], animal["respawn_at"]))

    def update_animals(self, dt):
        now, clock = time.time(), time.monotonic()
        players = [p for p in self.players.values() if p["ws"] is not None and p["zone"] == "surface"]
        for animal in self.animals.values():
            if animal["hp"] <= 0:
                if now >= animal["respawn_at"]:
                    x, y = animal["home"]
                    if self.blocked(x, y):
                        x, y = self.spawn()
                    animal.update(hp=ANIMALS[animal["species"]][0], x=x, y=y, respawn_at=0, next_turn=0)
                    self.save_animal(animal)
                    self.db.commit()
                continue
            if not any(distance(animal["x"], animal["y"], p) <= VIEW for p in players):
                continue
            if self.blocked(animal["x"], animal["y"]):
                animal["x"], animal["y"] = self.spawn()
            if clock >= animal["next_turn"]:
                angle = random.uniform(0, math.tau)
                animal.update(dx=math.cos(angle), dy=math.sin(angle), next_turn=clock + random.uniform(2, 5))
            x, y = animal["x"] + animal["dx"] * 28 * dt, animal["y"] + animal["dy"] * 28 * dt
            if not self.blocked(x, y):
                animal["x"], animal["y"] = x, y
            else:
                animal["next_turn"] = 0

    def attack_damage(self, p):
        sword = p["equipment"]["sword"]
        damage = 25 + (MATERIALS.index(sword) + 1) * 5 if sword in MATERIALS else 25
        return math.floor(damage * (BUFF_MULTIPLIER if p["buffs"]["strength"] > time.time() else 1))

    def update_boss(self, dt):
        for zone, b in self.bosses.items():
            if b["hp"] <= 0:
                if time.time() >= b["respawn_at"]:
                    b.update(hp=BOSS_STATS[zone][0], x=BOSS_HOME[0], y=BOSS_HOME[1], respawn_at=0)
                    self.save_boss(zone)
                    self.db.commit()
                continue
            candidates = [p for p in self.players.values() if p["zone"] == zone and p["hp"] > 0
                          and distance(b["x"], b["y"], p) < 400]
            if not candidates:
                continue
            target = min(candidates, key=lambda p: distance(b["x"], b["y"], p))
            d = distance(b["x"], b["y"], target)
            if d > 55:
                step = min(75 * dt, d - 55)
                b["x"] += (target["x"] - b["x"]) * step / d
                b["y"] += (target["y"] - b["y"]) * step / d
            elif time.monotonic() >= self.boss_attacks[zone]:
                self.damage(target, BOSS_STATS[zone][1])
                self.boss_attacks[zone] = time.monotonic() + 1.5

    def update_cave_mobs(self, dt):
        now = time.monotonic()
        players = [p for p in self.players.values()
                   if p["ws"] is not None and p["hp"] > 0 and p["zone"] in CAVE_LEVELS]
        active_tokens = {p["token"] for p in players}
        self.mob_spawn_times = {token: deadline for token, deadline in self.mob_spawn_times.items()
                                if token in active_tokens}
        for mob_id, mob in list(self.mobs.items()):
            nearby = [p for p in players if p["zone"] == mob["zone"]
                      and distance(mob["x"], mob["y"], p) <= VIEW]
            if not nearby:
                del self.mobs[mob_id]
                continue
            target = min(nearby, key=lambda p: distance(mob["x"], mob["y"], p))
            d = distance(mob["x"], mob["y"], target)
            _, damage, speed = CAVE_MOB_STATS[mob["zone"]]
            if 40 < d <= 500:
                step = min(speed * dt, d - 40)
                mob["x"] += (target["x"] - mob["x"]) * step / d
                mob["y"] += (target["y"] - mob["y"]) * step / d
            elif d <= 40 and now >= mob["next_attack"]:
                self.damage(target, damage)
                mob["next_attack"] = now + 1.5
        for p in players:
            if p["hp"] <= 0 or now < self.mob_spawn_times.get(p["token"], 0):
                continue
            self.mob_spawn_times[p["token"]] = now + MOB_SPAWN_INTERVAL
            zone_mobs = [mob for mob in self.mobs.values() if mob["zone"] == p["zone"]]
            if (len(zone_mobs) >= MOB_ZONE_LIMIT or
                    sum(distance(p["x"], p["y"], mob) <= 500 for mob in zone_mobs) >= MOB_NEARBY_LIMIT):
                continue
            for _ in range(12):
                angle, radius = random.uniform(0, math.tau), random.uniform(200, 320)
                x, y = p["x"] + math.cos(angle) * radius, p["y"] + math.sin(angle) * radius
                if (self.blocked(x, y, p["zone"]) or any(other["zone"] == p["zone"]
                        and math.hypot(other["x"] - x, other["y"] - y) < 110 for other in players)):
                    continue
                mob_id = self.next_mob_id
                self.next_mob_id += 1
                self.mobs[mob_id] = {"id": mob_id, "zone": p["zone"], "x": x, "y": y,
                                     "hp": CAVE_MOB_STATS[p["zone"]][0], "next_attack": now + 1}
                break

    def update_defenses(self):
        now = time.monotonic()
        for player in self.players.values():
            if player["ws"] is None:
                self.trigger_pit(player, now)
        for key in list(self.defense_shots):
            if self.defense_shots[key]["until"] <= now:
                del self.defense_shots[key]
        for key in list(self.defense_cooldowns):
            if self.defense_cooldowns[key] <= now:
                del self.defense_cooldowns[key]
        for (gx, gy, kind), piece in self.structures.items():
            if kind not in ("spikes", "turret"):
                continue
            owner = self.owners.get((gx, gy, kind))
            cx, cy = center(gx, gy)
            targets = [p for p in self.players.values() if p["zone"] == "surface" and p["hp"] > 0
                       and p["token"] != owner and not self.same_guild(owner, p["token"])
                       and math.hypot(p["x"] - cx, p["y"] - cy) <=
                       (24 if kind == "spikes" else 240)]
            if kind == "spikes":
                for target in targets:
                    cooldown = (gx, gy, kind, target["token"])
                    if cooldown not in self.defense_cooldowns:
                        self.damage(target, 12)
                        self.defense_cooldowns[cooldown] = now + 1
            elif targets:
                cooldown = (gx, gy, kind)
                if cooldown not in self.defense_cooldowns:
                    target = min(targets, key=lambda p: math.hypot(p["x"] - cx, p["y"] - cy))
                    self.damage(target, 12)
                    self.defense_cooldowns[cooldown] = now + 2
                    self.defense_shots[(gx, gy, kind)] = {"x": target["x"], "y": target["y"], "until": now + 0.3}

    def travel(self, p, gx, gy):
        if p["zone"] == "surface":
            if (gx, gy) not in self.entrances:
                return {"type": "notice", "message": "There is no cave entrance there."}
            p["return_pos"] = list(center(gx, gy))
            p["zone"] = "cave"
            p["x"], p["y"] = center(*CAVE_EXIT)
            message = "You entered cave level 1. Find the stairs down at 24, 24."
        elif p["zone"] in CAVE_LEVELS and (gx, gy) == CAVE_DOWN and p["zone"] != CAVE_LEVELS[-1]:
            p["zone"] = CAVE_LEVELS[CAVE_LEVELS.index(p["zone"]) + 1]
            p["x"], p["y"] = center(*CAVE_EXIT)
            message = f"You entered {CAVE_NAMES[p['zone']]}. Right-click the stairs to go back."
        elif p["zone"] in CAVE_LEVELS[1:] and (gx, gy) == CAVE_EXIT:
            p["zone"] = CAVE_LEVELS[CAVE_LEVELS.index(p["zone"]) - 1]
            p["x"], p["y"] = center(*CAVE_DOWN)
            message = f"You returned to {CAVE_NAMES[p['zone']]}."
        elif p["zone"] == "cave" and (gx, gy) == CAVE_EXIT:
            p["zone"] = "surface"
            x, y = p["return_pos"]
            options = [(x + dx * CELL, y + dy * CELL) for dx in (0, -1, 1, -2, 2)
                       for dy in (0, -1, 1, -2, 2)]
            destination = next(((x, y) for x, y in options if not self.blocked(x, y)), None)
            p["x"], p["y"] = destination if destination else self.spawn()
            message = "You returned to the surface."
        else:
            return {"type": "notice", "message": "There are no stairs or exits here."}
        p["dx"] = p["dy"] = 0
        p["sprinting"] = False
        p["swing"] = None
        self.save_player(p)
        self.db.commit()
        return {"type": "notice", "message": message}

    def station_action(self, p, msg):
        gx, gy = msg.get("gx"), msg.get("gy")
        if (p["zone"] != "surface" or not isinstance(gx, int) or isinstance(gx, bool)
                or not isinstance(gy, int) or isinstance(gy, bool)
                or not (0 <= gx < WORLD_SIZE // CELL and 0 <= gy < WORLD_SIZE // CELL)
                or math.hypot(p["x"] - center(gx, gy)[0], p["y"] - center(gx, gy)[1]) > REACH):
            return {"type": "notice", "message": "Move closer to the station."}
        action, material = msg.get("type"), msg.get("material")
        if action == "cook":
            meal = msg.get("meal")
            if not isinstance(meal, str) or meal not in MEALS:
                return {"type": "notice", "message": "Choose a valid meal."}
            if (gx, gy, "cooking") not in self.structures:
                return {"type": "notice", "message": "That cooking station is no longer there."}
            meat, _ = MEALS[meal]
            if p["inventory"].get(meat, 0) < 1 or p["berries"] < 1 or p["wood"] < 1:
                return {"type": "notice", "message": "Cooking needs 1 matching meat, 1 berry, and 1 wood."}
            p["inventory"][meat] -= 1
            p["berries"] -= 1
            p["wood"] -= 1
            p["inventory"][meal] = p["inventory"].get(meal, 0) + 1
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": f"Cooked {meal.replace('_', ' ')}."}
        if not isinstance(material, str) or material not in MATERIALS:
            return {"type": "notice", "message": "Choose a valid material."}
        station = "furnace" if action == "smelt" else "bench"
        if (gx, gy, station) not in self.structures:
            return {"type": "notice", "message": "That station is no longer there."}
        inv = p["inventory"]
        if action == "smelt":
            ore = material + "_ore"
            if inv.get(ore, 0) < 2 or p["wood"] < 1:
                return {"type": "notice", "message": "Smelting needs 2 ore and 1 wood."}
            inv[ore] -= 2
            p["wood"] -= 1
            item = material + "_ingot"
            inv[item] = inv.get(item, 0) + 1
        else:
            slot = msg.get("slot")
            if slot not in ("pick", "sword", "armor"):
                return {"type": "notice", "message": "Choose a pick, sword, or armor."}
            current = p["equipment"][slot]
            if current and MATERIALS.index(current) >= MATERIALS.index(material):
                return {"type": "notice", "message": "You already have this tier or better."}
            if p["protected"][slot]:
                return {"type": "notice", "message": "That item is protected. Use its recovery before replacing it."}
            cost = {"pick": 3, "sword": 4, "armor": 6}[slot]
            item = material + "_ingot"
            if inv.get(item, 0) < cost or p["wood"] < 2 or (material == "wildite" and inv.get("wild_trim", 0) < 1):
                return {"type": "notice", "message": "Not enough materials for that recipe."}
            inv[item] -= cost
            p["wood"] -= 2
            if material == "wildite":
                inv["wild_trim"] -= 1
            p["equipment"][slot] = material
        self.save_player(p)
        self.db.commit()
        return {"type": "notice", "message": f"{material.title()} {'refined' if action == 'smelt' else slot + ' crafted'}."}

    def act(self, p, msg, now):
        kind = msg.get("type")
        if kind == "move":
            dx, dy = msg.get("dx"), msg.get("dy")
            if number(dx) and number(dy):
                length = math.hypot(dx, dy)
                p["dx"], p["dy"] = (dx / length, dy / length) if length > 1 else (dx, dy)
                p["sprinting"] = msg.get("sprint") is True
            return
        if kind == "respawn" and p["hp"] <= 0:
            p["x"], p["y"] = self.spawn()
            p.update(hp=100, hunger=100, wood=0, berries=0, dx=0, dy=0, sprinting=False, zone="surface")
            self.save_player(p)
            self.db.commit()
            return
        if p["hp"] <= 0:
            return
        if self.loop is not None and self.loop["target"] == p["token"]:
            return {"type": "notice", "message": "You are trapped in a portal loop."}
        if kind == "portal_create":
            if not self.staff_at("player", p["token"]):
                return {"type": "notice", "message": "You need the Portal Staff."}
            gx, gy, radius = msg.get("gx"), msg.get("gy"), msg.get("radius")
            if (not all(isinstance(value, int) and not isinstance(value, bool) for value in (gx, gy, radius))
                    or not (0 <= gx < WORLD_SIZE // CELL and 0 <= gy < WORLD_SIZE // CELL)
                    or not 1 <= radius <= PORTAL_MAX_RADIUS):
                return {"type": "notice", "message": "Choose valid coordinates and a portal radius from 1 to 8 tiles."}
            if self.is_trapped(p, now):
                return {"type": "notice", "message": "You cannot create a portal while trapped."}
            if now - p["last_portal"] < 2:
                return {"type": "notice", "message": "Wait before creating another portal."}
            x, y = center(gx, gy)
            if self.blocked(x, y, p["zone"]):
                return {"type": "notice", "message": "The destination is blocked. Choose open ground."}
            self.portal = {"owner": p["token"], "zone": p["zone"], "entry": (p["x"], p["y"]),
                           "exit": (x, y), "radius": radius * CELL, "expires": now + PORTAL_DURATION}
            p["last_portal"] = now
            return {"type": "notice", "message": "Portal open for two minutes. Guildmates can press G to use it."}
        if kind == "portal_use":
            portal, side = self.portal, msg.get("side")
            if portal is None or now >= portal["expires"] or side not in ("entry", "exit") or p["zone"] != portal["zone"]:
                return {"type": "notice", "message": "There is no active portal here."}
            if self.is_trapped(p, now):
                return {"type": "notice", "message": "You cannot use a portal while trapped."}
            if p["token"] != portal["owner"] and not self.same_guild(p["token"], portal["owner"]):
                return {"type": "notice", "message": "Only the portal creator and their guild can use it."}
            source = portal[side]
            if math.hypot(p["x"] - source[0], p["y"] - source[1]) > portal["radius"]:
                return {"type": "notice", "message": "Move inside the portal first."}
            destination = portal["exit" if side == "entry" else "entry"]
            if self.blocked(*destination, p["zone"]):
                return {"type": "notice", "message": "The portal destination is blocked."}
            p["x"], p["y"] = destination
            p["dx"] = p["dy"] = 0
            p["sprinting"] = False
            p["swing"] = None
            p["teleport_seq"] += 1
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": "You travelled through the portal."}
        if kind == "loop_start":
            if not self.staff_at("player", p["token"]):
                return {"type": "notice", "message": "You need the Portal Staff."}
            if self.is_trapped(p, now) or self.loop is not None:
                return {"type": "notice", "message": "You cannot start a portal loop right now."}
            public_id = msg.get("target")
            target = next((other for other in self.players.values() if other["public_id"] == public_id), None)
            if (target is None or target is p or target["hp"] <= 0 or target["zone"] != p["zone"]
                    or distance(p["x"], p["y"], target) > REACH):
                return {"type": "notice", "message": "Choose a nearby living player."}
            if self.same_guild(p["token"], target["token"]):
                return {"type": "notice", "message": "You cannot trap a guild member."}
            self.loop = {"caster": p["token"], "target": target["token"], "started": now}
            return {"type": "notice", "message": "Holding portal loop. Release to deal damage."}
        if kind == "loop_stop":
            if self.loop is not None and self.loop["caster"] == p["token"]:
                self.finish_loop(now)
            return
        if kind == "drop":
            item, amount = msg.get("item"), msg.get("amount")
            if (not isinstance(item, str) or item not in ITEMS or not isinstance(amount, int)
                    or isinstance(amount, bool) or not 1 <= amount <= 1000000):
                return {"type": "notice", "message": "Choose a valid item and amount to drop."}
            if now - p["last_drop"] < 0.5:
                return {"type": "notice", "message": "Wait a moment before dropping more items."}
            if item == "portal_staff":
                if amount != 1 or not self.staff_at("player", p["token"]):
                    return {"type": "notice", "message": "You do not have the Portal Staff."}
                drop_id = self.add_drop(p["zone"], p["x"], p["y"], {item: 1})
                if drop_id is None:
                    raise RuntimeError("The Portal Staff could not be dropped.")
                self.move_staff("drop", drop_id)
                p["last_drop"] = now
                self.db.commit()
                return {"type": "notice", "message": "Portal Staff dropped."}
            store = p if item in ("wood", "berries") else p["inventory"]
            if store.get(item, 0) < amount:
                return {"type": "notice", "message": "You do not have that many items."}
            store[item] -= amount
            p["last_drop"] = now
            self.add_drop(p["zone"], p["x"], p["y"], {item: amount})
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": "Items dropped. Right-click the bag to pick them up."}
        if kind == "pickup":
            drop_id = msg.get("id")
            drop = self.drops.get(drop_id) if isinstance(drop_id, str) else None
            if (drop is None or drop["expires_at"] <= time.time() or drop["zone"] != p["zone"]
                    or distance(p["x"], p["y"], drop) > REACH):
                return {"type": "notice", "message": "That item bag is gone or out of reach."}
            for item, amount in drop["items"].items():
                if item == "portal_staff":
                    if amount != 1 or not self.staff_at("drop", drop_id):
                        raise RuntimeError("The Portal Staff item bag is inconsistent.")
                    self.move_staff("player", p["token"], p["token"])
                    continue
                store = p if item in ("wood", "berries") else p["inventory"]
                store[item] = store.get(item, 0) + amount
            self.remove_drop(drop_id)
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": "Items picked up."}
        if kind in ("equip", "unequip"):
            if kind == "equip":
                item = msg.get("item")
                if not isinstance(item, str) or item not in GEAR or p["inventory"].get(item, 0) < 1:
                    return {"type": "notice", "message": "Choose gear you are carrying."}
                material, slot = item.split("_")
            else:
                slot = msg.get("slot")
                if slot not in ("pick", "sword", "armor") or not p["equipment"][slot]:
                    return {"type": "notice", "message": "Choose equipped gear to unequip."}
            if p["protected"][slot]:
                return {"type": "notice", "message": "Remove protection before changing that gear."}
            previous = p["equipment"][slot]
            if previous:
                old_item = f"{previous}_{slot}"
                p["inventory"][old_item] = p["inventory"].get(old_item, 0) + 1
            if kind == "equip":
                p["inventory"][item] -= 1
                p["equipment"][slot] = material
            else:
                p["equipment"][slot] = ""
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": "Gear equipped." if kind == "equip" else "Gear moved to inventory."}
        if kind == "eat":
            if p["berries"] > 0 and (p["hunger"] < 100 or p["hp"] < 100):
                p["berries"] -= 1
                p["hunger"] = min(100, p["hunger"] + 25)
                p["hp"] = min(100, p["hp"] + 8)
                self.save_player(p)
                self.db.commit()
            return
        if kind == "eat_meal":
            meal = msg.get("meal")
            if not isinstance(meal, str) or meal not in MEALS:
                return {"type": "notice", "message": "Choose a valid meal."}
            if p["inventory"].get(meal, 0) < 1:
                return {"type": "notice", "message": "You do not have that meal."}
            p["inventory"][meal] -= 1
            effect = MEALS[meal][1]
            p["buffs"][effect] = time.time() + 120
            p["hunger"] = min(100, p["hunger"] + 35)
            p["hp"] = min(100, p["hp"] + 10)
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": f"{effect.title()} boosted for two minutes."}
        if kind in ("craft", "smelt", "cook"):
            return self.station_action(p, msg)
        if kind in ("protect", "unprotect"):
            slot = msg.get("slot")
            if slot not in ("pick", "sword", "armor") or not p["equipment"][slot]:
                return {"type": "notice", "message": "Choose equipped gear to protect."}
            if kind == "unprotect":
                if not p["protected"][slot]:
                    return {"type": "notice", "message": "That item is not protected."}
                p["protected"][slot] = False
                self.save_player(p)
                self.db.commit()
                return {"type": "notice", "message": f"Protection removed from your {slot}; it was not refunded."}
            if p["protected"][slot] or p["inventory"].get("recovery", 0) < 1:
                return {"type": "notice", "message": "You need an unused recovery item."}
            p["inventory"]["recovery"] -= 1
            p["protected"][slot] = True
            self.save_player(p)
            self.db.commit()
            return {"type": "notice", "message": f"Your {slot} will survive one death."}
        if kind in ("interact", "transfer"):
            gx, gy = msg.get("gx"), msg.get("gy")
            if (not isinstance(gx, int) or isinstance(gx, bool) or not isinstance(gy, int)
                    or isinstance(gy, bool) or not (0 <= gx < WORLD_SIZE // CELL and 0 <= gy < WORLD_SIZE // CELL)):
                return {"type": "notice", "message": "Invalid target."}
            cx, cy = center(gx, gy)
            if math.hypot(p["x"] - cx, p["y"] - cy) > REACH:
                return {"type": "notice", "message": "Move closer to use that."}
            if kind == "interact":
                piece_kind = msg.get("piece")
                if piece_kind == "cave":
                    if self.is_trapped(p, now):
                        return {"type": "notice", "message": "You cannot travel while trapped."}
                    return self.travel(p, gx, gy)
                if p["zone"] != "surface" or piece_kind not in ("door", "chest", "stash", "bench", "furnace", "cooking"):
                    return {"type": "notice", "message": "Choose a nearby usable object."}
                piece = self.structures.get((gx, gy, piece_kind))
                if piece is None:
                    return {"type": "notice", "message": "That piece is no longer there."}
                if piece_kind in STORAGE_PIECES:
                    return {"type": "chest", "gx": gx, "gy": gy, "storage": piece_kind}
                if piece_kind in ("bench", "furnace", "cooking"):
                    return {"type": "station", "gx": gx, "gy": gy, "station": piece_kind}
                if piece["opened"] and any(q["zone"] == "surface" and q["hp"] > 0 and abs(q["x"] - cx) < 43 and abs(q["y"] - cy) < 43
                                           for q in self.players.values()):
                    return {"type": "notice", "message": "The doorway is occupied."}
                piece["opened"] = not piece["opened"]
                self.save_structure((gx, gy, "door"))
                self.db.commit()
                return {"type": "notice", "message": "Door opened." if piece["opened"] else "Door closed."}
            storage_kind = msg.get("storage", "chest")
            chest = self.structures.get((gx, gy, storage_kind)) if storage_kind in STORAGE_PIECES else None
            resource, direction, amount = msg.get("resource"), msg.get("direction"), msg.get("amount")
            if (p["zone"] != "surface" or chest is None or resource not in ITEMS or direction not in ("deposit", "withdraw")
                    or not isinstance(amount, int) or isinstance(amount, bool) or not 1 <= amount <= 1000000):
                return {"type": "notice", "message": "Invalid chest transfer."}
            if resource == "portal_staff":
                reference = self.storage_reference(gx, gy)
                if amount != 1 or not self.staff_at("player" if direction == "deposit" else "storage",
                                                     p["token"] if direction == "deposit" else reference):
                    return {"type": "notice", "message": "The Portal Staff is not there."}
                if direction == "deposit":
                    self.move_staff("storage", reference)
                else:
                    self.move_staff("player", p["token"], p["token"])
                self.db.commit()
                return
            player_store = p if resource in ("wood", "berries") else p["inventory"]
            chest_store = chest if resource in ("wood", "berries") else self.chest_items[(gx, gy)]
            source, destination = (player_store, chest_store) if direction == "deposit" else (chest_store, player_store)
            if source.get(resource, 0) < amount:
                return {"type": "notice", "message": "Not enough resources for that transfer."}
            source[resource] -= amount
            destination[resource] = destination.get(resource, 0) + amount
            if resource not in ("wood", "berries"):
                self.db.execute("""INSERT INTO chest_items VALUES (?, ?, ?, ?)
                                ON CONFLICT (gx, gy, item) DO UPDATE SET amount=excluded.amount""",
                                (gx, gy, resource, chest_store.get(resource, 0)))
            self.save_structure((gx, gy, storage_kind))
            self.save_player(p)
            self.db.commit()
            return
        if kind not in ("attack", "build") or now - p["last_action"] < 0.4:
            return
        x, y = msg.get("x"), msg.get("y")
        if not number(x) or not number(y) or not (0 <= x < WORLD_SIZE and 0 <= y < WORLD_SIZE):
            return
        p["last_action"] = now
        gx, gy = int(x // CELL), int(y // CELL)
        cx, cy = center(gx, gy)
        if kind == "build":
            piece_kind = msg.get("piece", "wall")
            if not isinstance(piece_kind, str) or piece_kind not in BUILD_COSTS:
                return {"type": "notice", "message": "Choose a valid building piece."}
            if p["zone"] != "surface":
                return {"type": "notice", "message": "Build on the surface, not in the cave."}
            if (gx, gy) in self.entrances:
                return {"type": "notice", "message": "Cave entrances must stay clear."}
            owned_stash = self.stashes.get(p["token"])
            nearby_other = any(owner != p["token"] and (gx - sx) ** 2 + (gy - sy) ** 2 <= STASH_RANGE ** 2
                               for owner, (sx, sy) in self.stashes.items())
            if piece_kind == "stash":
                if owned_stash is not None:
                    return {"type": "notice", "message": "You already have a stash. Place it again if it is destroyed."}
                if nearby_other:
                    return {"type": "notice", "message": "Place your stash outside another stash's building area."}
            elif (owned_stash is None or
                  (gx - owned_stash[0]) ** 2 + (gy - owned_stash[1]) ** 2 > STASH_RANGE ** 2):
                return {"type": "notice", "message": "Build within 8 tiles of your stash. Place your free stash first."}
            elif nearby_other:
                return {"type": "notice", "message": "Only the owner can build in another stash's area."}
            cost = BUILD_COSTS[piece_kind]
            if p["wood"] < cost:
                return {"type": "notice", "message": f"Not enough wood. {piece_kind.title()} costs {cost}."}
            if math.hypot(p["x"] - cx, p["y"] - cy) > REACH:
                return {"type": "notice", "message": "Build closer to your survivor."}
            if tree_at(gx, gy) and self.trees.get((gx, gy), 3) > 0:
                return {"type": "notice", "message": "Clear the tree before building here."}
            if piece_kind in SOLID_PIECES:
                if ((gx, gy) in self.walls or any((gx, gy, k) in self.structures for k in SOLID_PIECES if k != "wall")
                        or any((gx, gy, k) in self.structures for k in ("pit", "hopper"))
                        or any(q["zone"] == "surface" and q["hp"] > 0 and abs(q["x"] - cx) < 46 and abs(q["y"] - cy) < 46
                               for q in self.players.values())):
                    return {"type": "notice", "message": "That space is occupied."}
            elif piece_kind in ("pit", "hopper") and ((gx, gy) in self.walls
                    or any((gx, gy, k) in self.structures for k in SOLID_PIECES if k != "wall")):
                return {"type": "notice", "message": "That space is occupied."}
            elif (gx, gy, piece_kind) in self.structures:
                return {"type": "notice", "message": f"There is already a {piece_kind} here."}
            p["wood"] -= cost
            if piece_kind == "wall":
                self.walls[(gx, gy)] = 100
                self.db.execute("INSERT INTO walls VALUES (?, ?, ?)", (gx, gy, 100))
            else:
                key = (gx, gy, piece_kind)
                self.structures[key] = {"hp": 300 if piece_kind == "reinforced" else 100,
                                        "opened": False, "wood": 0, "berries": 0}
                self.save_structure(key)
                if piece_kind in ("spikes", "turret", "pit", "stash"):
                    self.owners[key] = p["token"]
                    self.db.execute("INSERT INTO structure_owners VALUES (?, ?, ?, ?)", (*key, p["token"]))
                    if piece_kind == "stash":
                        self.stashes[p["token"]] = (gx, gy)
        else:
            targets = []
            target_kind = msg.get("targetKind")
            if target_kind is not None and target_kind not in (*BUILD_COSTS, "player", "tree", "ore", "boss", "animal", "mob"):
                return {"type": "notice", "message": "Invalid attack target."}
            p["swing_seq"] += 1
            p["swing"] = {"seq": p["swing_seq"], "x": x, "y": y,
                          "kind": "mine" if target_kind == "ore" else "attack",
                          "tool": p["equipment"]["pick" if target_kind == "ore" else "sword"],
                          "until": now + 0.5}
            if target_kind == "mob":
                mob_id = msg.get("mobId")
                if not isinstance(mob_id, int) or isinstance(mob_id, bool):
                    return {"type": "notice", "message": "Choose a cave monster."}
                mob = self.mobs.get(mob_id)
                if (mob is None or mob["zone"] != p["zone"] or distance(p["x"], p["y"], mob) > REACH
                        or distance(x, y, mob) > 40):
                    return {"type": "notice", "message": "Move closer to a cave monster."}
                mob["hp"] -= self.attack_damage(p)
                if mob["hp"] <= 0:
                    del self.mobs[mob_id]
                return
            if target_kind == "animal":
                animal_id = msg.get("animalId")
                if not isinstance(animal_id, int) or isinstance(animal_id, bool):
                    return {"type": "notice", "message": "Choose an animal."}
                animal = self.animals.get(animal_id)
                if (p["zone"] != "surface" or animal is None or animal["hp"] <= 0
                        or distance(p["x"], p["y"], animal) > REACH or distance(x, y, animal) > 40):
                    return {"type": "notice", "message": "Move closer to a living animal."}
                animal["hp"] = max(0, animal["hp"] - self.attack_damage(p))
                if animal["hp"] == 0:
                    animal["respawn_at"] = time.time() + 180
                    meat = ANIMALS[animal["species"]][1]
                    p["inventory"][meat] = p["inventory"].get(meat, 0) + 2
                self.save_animal(animal)
                self.save_player(p)
                self.db.commit()
                if animal["hp"] == 0:
                    return {"type": "notice", "message": f"Collected 2 {meat.replace('_', ' ')}."}
                return
            if p["zone"] in CAVE_LEVELS and target_kind == "ore":
                material = ore_at(gx, gy, p["zone"])
                if material is None or math.hypot(p["x"] - cx, p["y"] - cy) > REACH:
                    return {"type": "notice", "message": "Move closer to a vein."}
                pick = p["equipment"]["pick"]
                tier = MATERIALS.index(material)
                if tier > 0 and (pick not in MATERIALS or MATERIALS.index(pick) < tier - 1):
                    return {"type": "notice", "message": f"You need a {MATERIALS[tier - 1]} pick or better."}
                vein_key = (gx, gy) if p["zone"] == "cave" else (p["zone"], gx, gy)
                veins = self.veins if p["zone"] == "cave" else self.deep_veins
                hp, respawn = veins.get(vein_key, (3, 0))
                if hp <= 0 and time.time() >= respawn:
                    hp, respawn = 3, 0
                if hp <= 0:
                    return {"type": "notice", "message": "This vein is depleted. It will regrow."}
                hp -= 1
                if hp == 0:
                    respawn = time.time() + 180
                veins[vein_key] = (hp, respawn)
                if p["zone"] == "cave":
                    self.db.execute("""INSERT INTO veins VALUES (?, ?, ?, ?)
                                    ON CONFLICT (gx, gy) DO UPDATE SET hp=excluded.hp, respawn_at=excluded.respawn_at""",
                                    (gx, gy, hp, respawn))
                else:
                    self.db.execute("""INSERT INTO deep_veins VALUES (?, ?, ?, ?, ?)
                                    ON CONFLICT (zone, gx, gy) DO UPDATE SET hp=excluded.hp,
                                    respawn_at=excluded.respawn_at""", (p["zone"], gx, gy, hp, respawn))
                item = material + "_ore"
                p["inventory"][item] = p["inventory"].get(item, 0) + 1
                self.save_player(p)
                self.db.commit()
                return
            if p["zone"] in CAVE_LEVELS and target_kind == "boss":
                b = self.bosses[p["zone"]]
                if b["hp"] <= 0 or distance(p["x"], p["y"], b) > REACH or distance(x, y, b) > 40:
                    return {"type": "notice", "message": "Move closer to the cave boss."}
                damage = self.attack_damage(p)
                b["hp"] = max(0, b["hp"] - damage)
                rewards = []
                if b["hp"] == 0:
                    b["respawn_at"] = time.time() + 120
                    if p["zone"] == CAVE_LEVELS[-1]:
                        p["inventory"]["recovery"] = p["inventory"].get("recovery", 0) + 1
                        rewards.append("a recovery orb")
                    if random.random() < 0.25:
                        p["inventory"]["wild_trim"] = p["inventory"].get("wild_trim", 0) + 1
                        rewards.append("a wild trim")
                self.save_boss(p["zone"])
                self.save_player(p)
                self.db.commit()
                if b["hp"] == 0:
                    return {"type": "notice", "message": "Boss defeated!" +
                            (" You found " + " and ".join(rewards) + "." if rewards else "")}
                return
            for other in self.players.values():
                if (target_kind in (None, "player") and other is not p and other["zone"] == p["zone"]
                        and other["hp"] > 0 and distance(p["x"], p["y"], other) <= REACH):
                    if distance(x, y, other) <= 35:
                        targets.append((distance(x, y, other), "player", other))
            if p["zone"] == "surface" and math.hypot(p["x"] - cx, p["y"] - cy) <= REACH and math.hypot(x - cx, y - cy) <= 45:
                if target_kind in (None, "wall") and (gx, gy) in self.walls:
                    targets.append((math.hypot(x - cx, y - cy), "wall", (gx, gy)))
                for structure_kind in BUILD_COSTS:
                    key = (gx, gy, structure_kind)
                    if target_kind == structure_kind and key in self.structures:
                        targets.append((math.hypot(x - cx, y - cy), "structure", key))
                if target_kind in (None, "tree") and tree_at(gx, gy) and self.trees.get((gx, gy), 3) > 0:
                    targets.append((math.hypot(x - cx, y - cy), "tree", (gx, gy)))
            if not targets:
                return
            _, target_type, target = min(targets, key=lambda item: item[0])
            damage = self.attack_damage(p)
            if target_type == "player":
                if self.same_guild(p["token"], target["token"]):
                    return {"type": "notice", "message": "You cannot attack a guild member."}
                self.damage(target, damage)
                self.save_player(target)
            elif target_type == "wall":
                self.walls[target] -= damage
                if self.walls[target] <= 0:
                    del self.walls[target]
                    self.db.execute("DELETE FROM walls WHERE gx = ? AND gy = ?", target)
                else:
                    self.db.execute("UPDATE walls SET hp = ? WHERE gx = ? AND gy = ?",
                                    (self.walls[target], *target))
            elif target_type == "structure":
                self.structures[target]["hp"] -= damage
                if self.structures[target]["hp"] <= 0:
                    piece = self.structures[target]
                    if target[2] == "stash":
                        items = dict(self.chest_items.get(target[:2], {}))
                        items.update(wood=piece["wood"], berries=piece["berries"])
                        has_staff = self.staff_at("storage", self.storage_reference(*target[:2]))
                        if has_staff:
                            items["portal_staff"] = 1
                        drop_id = self.add_drop("surface", *center(*target[:2]), items)
                        if has_staff:
                            if drop_id is None:
                                raise RuntimeError("The Portal Staff could not be dropped.")
                            self.move_staff("drop", drop_id)
                        owner = self.owners.get(target)
                        if owner is not None:
                            self.stashes.pop(owner, None)
                    elif target[2] == "chest" and self.staff_at("storage", self.storage_reference(*target[:2])):
                        self.move_staff("player", self.portal_staff["last_holder"])
                    del self.structures[target]
                    self.db.execute("DELETE FROM structures WHERE gx = ? AND gy = ? AND kind = ?", target)
                    if target in self.owners:
                        del self.owners[target]
                        self.db.execute("DELETE FROM structure_owners WHERE gx = ? AND gy = ? AND kind = ?", target)
                    if target[2] in STORAGE_PIECES:
                        self.chest_items.pop(target[:2], None)
                        self.db.execute("DELETE FROM chest_items WHERE gx = ? AND gy = ?", target[:2])
                else:
                    self.save_structure(target)
            else:
                hp = self.trees.get(target, 3) - 1
                self.trees[target] = hp
                self.db.execute("""INSERT INTO trees VALUES (?, ?, ?)
                                ON CONFLICT (gx, gy) DO UPDATE SET hp=excluded.hp""", (*target, hp))
                p["wood"] += 2
                if hp == 0:
                    p["berries"] += 2
        self.save_player(p)
        self.db.commit()

    def connected_roof(self, p):
        start = (int(p["x"] // CELL), int(p["y"] // CELL))
        if (*start, "roof") not in self.structures:
            return set()
        found = {start}
        pending = [start]
        while pending:
            gx, gy = pending.pop()
            for cell in ((gx - 1, gy), (gx + 1, gy), (gx, gy - 1), (gx, gy + 1)):
                if cell not in found and (*cell, "roof") in self.structures:
                    found.add(cell)
                    pending.append(cell)
        return found

    def state(self, p):
        min_x = max(0, int((p["x"] - VIEW) // CELL))
        max_x = min(WORLD_SIZE // CELL - 1, int((p["x"] + VIEW) // CELL))
        min_y = max(0, int((p["y"] - VIEW) // CELL))
        max_y = min(WORLD_SIZE // CELL - 1, int((p["y"] + VIEW) // CELL))
        trees = []
        walls = []
        ores = []
        for gx in range(min_x, max_x + 1):
            for gy in range(min_y, max_y + 1):
                if p["zone"] == "surface":
                    if tree_at(gx, gy) and self.trees.get((gx, gy), 3) > 0:
                        trees.append([gx, gy, self.trees.get((gx, gy), 3)])
                    if (gx, gy) in self.walls:
                        walls.append([gx, gy, self.walls[(gx, gy)]])
                else:
                    material = ore_at(gx, gy, p["zone"])
                    hp, respawn = (self.veins.get((gx, gy), (3, 0)) if p["zone"] == "cave"
                                   else self.deep_veins.get((p["zone"], gx, gy), (3, 0)))
                    if material and (hp > 0 or time.time() >= respawn):
                        ores.append([gx, gy, material])
        faded_roofs = self.connected_roof(p) if p["zone"] == "surface" else set()
        structures = [{"gx": gx, "gy": gy, "kind": kind, "hp": piece["hp"],
                       "opened": piece["opened"], "wood": piece["wood"], "berries": piece["berries"],
                       "items": {**self.chest_items.get((gx, gy), {}),
                                 **({"portal_staff": 1} if self.staff_at("storage", self.storage_reference(gx, gy)) else {})}
                       if kind in STORAGE_PIECES else {},
                       "isOwner": self.owners.get((gx, gy, kind)) == p["token"],
                       "shot": self.defense_shots.get((gx, gy, kind)),
                       "faded": kind == "roof" and (gx, gy) in faded_roofs}
                      for (gx, gy, kind), piece in self.structures.items()
                      if p["zone"] == "surface" and min_x <= gx <= max_x and min_y <= gy <= max_y]
        clock = time.monotonic()
        players = [{"id": q["token"] == p["token"], "publicId": q["public_id"],
                    "name": q["name"], "guildName": self.guilds[self.guild_members[q["token"]]]["name"]
                    if q["token"] in self.guild_members else None, "x": q["x"], "y": q["y"],
                    "hp": q["hp"], "sleeping": q["ws"] is None,
                    "looped": self.loop is not None and self.loop["target"] == q["token"],
                    "swing": ({key: q["swing"][key] for key in ("seq", "x", "y", "kind", "tool")}
                              if q["swing"] and q["ws"] is not None and q["swing"]["until"] > clock else None)}
                   for q in self.players.values() if q["zone"] == p["zone"] and distance(p["x"], p["y"], q) <= VIEW]
        if p["zone"] == "surface":
            portals = [(gx, gy, "CAVE") for gx, gy in self.entrances]
        else:
            portals = [(*CAVE_EXIT, "EXIT" if p["zone"] == "cave" else "UP")]
            if p["zone"] in CAVE_LEVELS[:-1]:
                portals.append((*CAVE_DOWN, "DOWN"))
        entrances = [[gx, gy, label] for gx, gy, label in portals
                     if min_x <= gx <= max_x and min_y <= gy <= max_y]
        current_boss = self.bosses.get(p["zone"])
        boss = (dict(current_boss, maxHp=BOSS_STATS[p["zone"]][0], level=CAVE_LEVELS.index(p["zone"]) + 1)
                if current_boss and distance(p["x"], p["y"], current_boss) <= VIEW else None)
        animals = [{"id": a["id"], "species": a["species"], "x": a["x"], "y": a["y"],
                    "hp": a["hp"], "maxHp": ANIMALS[a["species"]][0]}
                   for a in self.animals.values() if p["zone"] == "surface" and a["hp"] > 0
                   and distance(p["x"], p["y"], a) <= VIEW]
        mobs = [{"id": mob["id"], "x": mob["x"], "y": mob["y"], "hp": mob["hp"],
                 "maxHp": CAVE_MOB_STATS[mob["zone"]][0], "level": CAVE_LEVELS.index(mob["zone"]) + 1}
                for mob in self.mobs.values() if mob["zone"] == p["zone"] and distance(p["x"], p["y"], mob) <= VIEW]
        now = time.time()
        drops = [{"id": drop["id"], "x": drop["x"], "y": drop["y"]}
                 for drop in self.drops.values() if drop["zone"] == p["zone"] and drop["expires_at"] > now
                 and distance(p["x"], p["y"], drop) <= VIEW]
        portal = self.portal
        visible_portal = None
        if (portal and portal["zone"] == p["zone"] and clock < portal["expires"]
                and any(math.hypot(p["x"] - point[0], p["y"] - point[1]) <= VIEW + portal["radius"]
                        for point in (portal["entry"], portal["exit"]))):
            visible_portal = {"entry": portal["entry"], "exit": portal["exit"], "radius": portal["radius"],
                              "remaining": math.ceil(portal["expires"] - clock),
                              "canUse": p["token"] == portal["owner"] or self.same_guild(p["token"], portal["owner"])}
        return {"type": "state", "you": {"x": p["x"], "y": p["y"], "hp": p["hp"],
                "hunger": p["hunger"], "wood": p["wood"], "berries": p["berries"], "zone": p["zone"],
                "inventory": {**p["inventory"], **({"portal_staff": 1} if self.staff_at("player", p["token"]) else {})},
                "hasPortalStaff": self.staff_at("player", p["token"]),
                "equipment": p["equipment"], "protected": p["protected"],
                "buffs": {effect: max(0, math.ceil(expiry - now)) for effect, expiry in p["buffs"].items()},
                "teleportSeq": p["teleport_seq"], "trapped": self.is_trapped(p, clock),
                "stash": self.stashes.get(p["token"])},
                "players": players, "trees": trees, "walls": walls,
                "structures": structures, "ores": ores, "entrances": entrances, "boss": boss, "animals": animals, "mobs": mobs,
                "drops": drops, "portal": visible_portal,
                "worldSize": WORLD_SIZE, "social": self.social_state(p), "guild": self.guild_state(p)}


async def websocket(request):
    ws = web.WebSocketResponse(heartbeat=20, max_msg_size=4096)
    await ws.prepare(request)
    world = request.app["world"]
    player = None
    session = None
    try:
        async for message in ws:
            if message.type != WSMsgType.TEXT:
                continue
            try:
                data = json.loads(message.data)
            except json.JSONDecodeError:
                await ws.send_json({"type": "error", "message": "Invalid message."})
                continue
            if not isinstance(data, dict):
                continue
            if player is None:
                if data.get("type") != "join":
                    await ws.send_json({"type": "error", "message": "Join the world first."})
                    continue
                try:
                    method = data.get("method", "guest")
                    token = data.get("token", "")
                    if not isinstance(token, str):
                        raise ValueError("Invalid session.")
                    if method == "session":
                        player = world.sessions.get(token)
                        if player is None:
                            raise ValueError("Session expired. Please log in again.")
                        if player["ws"] is not None:
                            raise ValueError("This survivor is already connected.")
                        session = token
                    elif method in ("login", "register"):
                        username, password = data.get("name"), data.get("password")
                        if not world.allow_auth(request.remote or "unknown"):
                            raise ValueError("Too many attempts. Please wait a minute and try again.")
                        if (not isinstance(username, str)
                                or not re.fullmatch(r"[A-Za-z0-9_-]{2,16}", username)
                                or not isinstance(password, str)
                                or not 8 <= len(password) <= 128):
                            raise ValueError("Use a 2–16 character username and a password of 8–128 characters.")
                        if method == "register":
                            async with request.app["auth_limit"]:
                                hashed = await asyncio.to_thread(password_hasher.hash, password)
                            player = world.register(username, hashed)
                        else:
                            account = world.account(username)
                            try:
                                async with request.app["auth_limit"]:
                                    valid = await asyncio.to_thread(
                                        password_hasher.verify, account[0] if account else DUMMY_PASSWORD_HASH, password
                                    )
                            except VerifyMismatchError:
                                valid = False
                            if account is None or not valid:
                                raise ValueError("Incorrect username or password.")
                            player = world.players[account[1]]
                            if player["ws"] is not None:
                                raise ValueError("This survivor is already connected.")
                        for old_session, owner in list(world.sessions.items()):
                            if owner is player:
                                del world.sessions[old_session]
                        session = secrets.token_urlsafe(32)
                        world.sessions[session] = player
                    elif method == "guest":
                        player = world.join(token)
                    else:
                        raise ValueError("Choose login, registration, or guest play.")
                except ValueError as exc:
                    await ws.send_json({"type": "error", "message": str(exc)})
                    await ws.close()
                    break
                player["ws"] = ws
                await ws.send_json({"type": "joined", "token": session or player["token"],
                                    "name": player["name"], "account": session is not None})
            else:
                kind = data.get("type")
                if kind in ("friend_request", "friend_accept", "friend_decline", "friend_cancel", "friend_remove",
                            "teleport_request", "teleport_accept", "teleport_decline", "teleport_cancel"):
                    result = world.social_action(player, data, time.monotonic())
                elif kind in ("guild_create", "guild_invite", "guild_accept", "guild_decline", "guild_cancel",
                              "guild_leave", "guild_kick", "guild_transfer", "guild_disband"):
                    result = world.guild_action(player, data)
                elif kind in ("chat", "guild_chat"):
                    guild_id = world.guild_members.get(player["token"])
                    if kind == "guild_chat" and guild_id is None:
                        await ws.send_json({"type": "notice", "message": "Join a guild to use guild chat."})
                        continue
                    result = world.chat_message(player, data.get("text"), time.monotonic())
                    if result["type"] == "chat":
                        result["type"] = kind
                        peers = [nearby["ws"] for nearby in world.players.values()
                                 if nearby["ws"] is not None and not nearby["ws"].closed
                                 and ((kind == "guild_chat" and world.guild_members.get(nearby["token"]) == guild_id)
                                      or (kind == "chat" and nearby["zone"] == player["zone"]
                                          and distance(player["x"], player["y"], nearby) <= VIEW))]
                        for peer in peers:
                            try:
                                await asyncio.wait_for(peer.send_json(result), timeout=0.1)
                            except (asyncio.TimeoutError, ConnectionError):
                                await peer.close()
                        result = None
                else:
                    result = world.act(player, data, time.monotonic())
                if result:
                    await ws.send_json(result)
    finally:
        if player is not None and player["ws"] is ws:
            player["ws"] = None
            player["dx"] = player["dy"] = 0
            player["sprinting"] = False
            player["swing"] = None
            world.teleport_requests = {pair: expiry for pair, expiry in world.teleport_requests.items()
                                       if player["token"] not in pair}
            world.chat_times.pop(player["token"], None)
            world.save_player(player)
            world.db.commit()
    return ws


async def index(request):
    return web.FileResponse(ROOT / "index.html")


async def run_world(app):
    world = app["world"]
    last = time.monotonic()
    last_save = last
    try:
        while True:
            await asyncio.sleep(TICK)
            now = time.monotonic()
            world.step(min(now - last, 0.25))
            last = now
            for p in list(world.players.values()):
                if p["ws"] is not None and not p["ws"].closed:
                    try:
                        await asyncio.wait_for(p["ws"].send_json(world.state(p)), timeout=0.1)
                    except (asyncio.TimeoutError, ConnectionError):
                        await p["ws"].close()
            if now - last_save >= 2:
                world.save()
                last_save = now
    finally:
        world.save()


async def world_context(app):
    task = asyncio.create_task(run_world(app))
    yield
    task.cancel()
    with contextlib.suppress(asyncio.CancelledError):
        await task
    app["world"].db.close()


def create_app(database=None):
    app = web.Application()
    if database is None:
        database = os.environ.get("DATABASE_URL", ROOT / "world.sqlite3")
        if isinstance(database, str) and not database.startswith(("postgres://", "postgresql://")):
            raise ValueError("DATABASE_URL must be a PostgreSQL connection URL.")
    app["world"] = World(database)
    app["auth_limit"] = asyncio.Semaphore(2)
    app.router.add_get("/", index)
    app.router.add_get("/ws", websocket)
    app.cleanup_ctx.append(world_context)
    return app


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO)
    web.run_app(create_app(), host="0.0.0.0", port=int(os.environ.get("PORT", "8080")))
