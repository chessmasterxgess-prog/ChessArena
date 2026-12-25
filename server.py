"""Chess server. Run: python server.py  then open http://localhost:8000"""
import hashlib, hmac, json, os, re, secrets, sqlite3, statistics, threading, time, traceback
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
DB = sqlite3.connect(os.path.join(HERE, "chess.db"), check_same_thread=False)
DB.execute("CREATE TABLE IF NOT EXISTS docs (name TEXT PRIMARY KEY, data TEXT NOT NULL)")
last_seen, invites, fails = {}, {}, {}


def save(path, data):
    with DB:  # each write is one transaction
        DB.execute("REPLACE INTO docs VALUES (?, ?)", (os.path.basename(path), json.dumps(data)))


def load_json(name, default):
    row = DB.execute("SELECT data FROM docs WHERE name = ?", (name,)).fetchone()
    if row:
        return json.loads(row[0])
    path = os.path.join(HERE, name)  # first run: bring over the old file
    if not os.path.exists(path):
        return default
    with open(path) as f:
        data = json.load(f)
    save(path, data)
    return data

USERS_FILE = os.path.join(HERE, "users.json")
users = load_json("users.json", {})
SESS_FILE = os.path.join(HERE, "sessions.json")
sessions = load_json("sessions.json", {})
games, lock = {}, threading.Lock()


# chess rules: the server checks every online move
KNIGHT = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
KING = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
RAYS = {"r": KING[:4], "b": KING[4:], "q": KING}
SQUARES = {f + str(8 - r): r * 8 + i for r in range(8) for i, f in enumerate("abcdefgh")}
START = ("rnbqkbnr" + "p" * 8 + "." * 32 + "P" * 8 + "RNBQKBNR", True, "KQkq", -1)


def attacked(b, sq, by_white):
    r, f = divmod(sq, 8)

    def at(y, x):
        return b[y * 8 + x] if 0 <= y < 8 and 0 <= x < 8 else ""

    def side(p):
        return p.upper() if by_white else p

    if side("p") in (at(r + (1 if by_white else -1), f - 1), at(r + (1 if by_white else -1), f + 1)):
        return True
    if any(at(r + dy, f + dx) == side("n") for dx, dy in KNIGHT) or any(at(r + dy, f + dx) == side("k") for dx, dy in KING):
        return True
    for dx, dy in KING:
        y, x = r + dy, f + dx
        while at(y, x) == ".":
            y, x = y + dy, x + dx
        if at(y, x) in (side("q"), side("b" if dx and dy else "r")):
            return True
    return False


def apply(pos, a, c, promo="q"):
    board, white, castle, ep = pos
    b = list(board)
    p = b[a]
    kind = p.lower()
    if kind == "p" and c == ep:
        b[c + (8 if white else -8)] = "."
    b[c], b[a] = p, "."
    if kind == "p" and c // 8 in (0, 7):
        b[c] = promo.upper() if white else promo
    if kind == "k" and abs(c - a) == 2:
        rook, dest = (a + 3, a + 1) if c > a else (a - 4, a - 1)
        b[dest], b[rook] = b[rook], "."
    for sq, flags in ((60, "KQ"), (63, "K"), (56, "Q"), (4, "kq"), (7, "k"), (0, "q")):
        if sq in (a, c):
            castle = "".join(x for x in castle if x not in flags)
    return "".join(b), not white, castle, (a + c) // 2 if kind == "p" and abs(c - a) == 16 else -1


def legal(pos):
    b, white, castle, ep = pos
    own = str.isupper if white else str.islower
    out = []
    for a, p in enumerate(b):
        if not own(p):
            continue
        r, f = divmod(a, 8)
        kind, targets = p.lower(), []
        if kind == "p":
            d = -1 if white else 1
            if b[a + 8 * d] == ".":
                targets.append(a + 8 * d)
                if r == (6 if white else 1) and b[a + 16 * d] == ".":
                    targets.append(a + 16 * d)
            for dx in (-1, 1):
                if 0 <= f + dx < 8:
                    t = a + 8 * d + dx
                    if t == ep or (b[t] != "." and not own(b[t])):
                        targets.append(t)
        else:
            for dx, dy in KNIGHT if kind == "n" else KING if kind == "k" else RAYS[kind]:
                y, x = r + dy, f + dx
                while 0 <= y < 8 and 0 <= x < 8 and not own(b[y * 8 + x]):
                    targets.append(y * 8 + x)
                    if b[y * 8 + x] != "." or kind in "nk":
                        break
                    y, x = y + dy, x + dx
            if kind == "k" and a == (60 if white else 4) and not attacked(b, a, not white):
                if ("K" if white else "k") in castle and b[a + 1] == b[a + 2] == "." and not attacked(b, a + 1, not white):
                    targets.append(a + 2)
                if ("Q" if white else "q") in castle and b[a - 1] == b[a - 2] == b[a - 3] == "." and not attacked(b, a - 1, not white):
                    targets.append(a - 2)
        for c in targets:
            after = apply(pos, a, c)[0]
            if not attacked(after, after.index("K" if white else "k"), not white):
                out.append((a, c))
    return out


def play_move(g, m):
    a, c, promo, pos = SQUARES.get(m.get("from")), SQUARES.get(m.get("to")), m.get("promotion") or "q", g["pos"]
    if (a, c) not in legal(pos) or promo not in ("q", "r", "b", "n"):
        return False
    g["quiet"] = g["quiet"] + 1 if pos[0][a] not in "Pp" and pos[0][c] == "." else 0
    g["pos"] = apply(pos, a, c, promo)
    g["keys"].append(g["pos"])
    return True


def result(g):
    b, white = g["pos"][:2]
    if not legal(g["pos"]):
        if attacked(b, b.index("K" if white else "k"), not white):
            return ("b" if white else "w"), "Checkmate."
        return None, "Stalemate."
    rest = [p.lower() for p in b if p not in ".Kk"]
    if not rest or rest in (["b"], ["n"]):
        return None, "Draw: not enough pieces."
    if g["quiet"] >= 100:
        return None, "Draw: fifty-move rule."
    if g["keys"].count(g["pos"]) >= 3:
        return None, "Draw: threefold repetition."


# private knockout tournaments, saved to disk
TOUR_FILE = os.path.join(HERE, "tournaments.json")
tours = load_json("tournaments.json", {})


def pairs(names):
    return [[a, names[i * 2 + 1], None] if i * 2 + 1 < len(names) else [a, None, a] for i, a in enumerate(names[::2])]


def advance(t):
    if all(m[2] for m in t["rounds"][-1]):
        names = [m[2] for m in t["rounds"][-1]]
        if len(names) == 1:
            t["status"], t["champion"], t["ended"] = "done", names[0], time.strftime("%b %d, %Y")
            u = users[names[0].lower()]
            u["trophies"] = u.get("trophies", 0) + 1
            if t["code"].startswith("S"):
                u.setdefault("titles", []).append("Season champion, " + t["ended"])
            save(USERS_FILE, users)
        else:
            t["rounds"].append(pairs(names[::-1] if len(names) % 2 else names))
    save(TOUR_FILE, tours)


def tournament(me, d):
    act = d.get("action")
    if act == "create" and d.get("size") in (4, 8) and d.get("tc") in (60, 180, 300, 600):
        if sum(t["host"] == me and t["status"] != "done" for t in tours.values()) >= 3:
            return {"error": "Finish one of your tournaments first."}
        code = secrets.token_hex(2).upper()
        tours[code] = {"code": code, "host": me, "size": d["size"], "tc": d["tc"], "players": [me],
                       "rounds": [], "status": "open", "champion": None}
        c = clubs.get(str(d.get("club", "")).lower())
        if c and me in c["members"]:
            tours[code]["club"] = c["name"]
    elif act in ("join", "start"):
        t = tours.get(str(d.get("code", "")).strip().upper())
        if not t:
            return {"error": "No tournament with that code."}
        if t["status"] != "open":
            return {"error": "That tournament has already started."}
        if act == "join":
            if me in t["players"]:
                return {"error": "You are already registered."}
            if len(t["players"]) >= t["size"]:
                return {"error": "That tournament is full."}
            if t["code"].startswith("S") and points(me) < 6:
                return {"error": "Earn 6 season points to qualify."}
            if t.get("club") and me not in clubs.get(t["club"].lower(), {}).get("members", []):
                return {"error": "Only members of " + t["club"] + " can join."}
            t["players"].append(me)
        elif (t["host"] == me and len(t["players"]) > 1) or (not t["host"] and me in t["players"] and len(t["players"]) >= 4):
            names = t["players"][:]
            secrets.SystemRandom().shuffle(names)
            t["rounds"], t["status"] = [pairs(names)], "active"
    save(TOUR_FILE, tours)
    mine = [t for t in tours.values() if me in t["players"]]
    return {"tours": mine[::-1][:15], "trophies": users[me.lower()].get("trophies", 0)}


def opponent(me, tc, inc, room, now, skip=None, ranked=True):
    """Closest-rated waiting game. The allowed rating gap grows while someone waits."""
    f = FIELD.get(tc, "elo")
    mine, found = users[me.lower()].get(f, 400), []
    for gid, g in games.items():
        if gid == skip or g["black"] or g["over"] or g["white"] == me or now - g["seen"] >= 5 or g["room"] != room or (not room and g["ranked"] != ranked):
            continue
        if not room and (g["tc"] != tc or g["inc"] != inc):
            continue
        gap = abs(users[g["white"].lower()].get(f, 400) - mine)
        if room or gap <= 100 + 20 * (now - g["born"]):
            found.append((gap, g["born"], gid))
    return min(found)[2] if found else None


# online game archive, seasons, clubs, reputation and fair play


past_games = load_json("history.json", [])
clubs = load_json("clubs.json", {})


def keep_history():
    save(os.path.join(HERE, "history.json"), past_games[-2000:])


def archive(g, winner, why):
    names = {"w": g["white"], "b": g["black"]}
    loser = {"w": "b", "b": "w"}.get(winner)
    quit_name, flags = None, []
    if loser and "resigned or left" in why and len(g["moves"]) < 10:
        quit_name = names[loser]
    if loser and "ran out of time" in why and time.time() - g.get("ping", {}).get(loser, g["born"]) > 30:
        quit_name = names[loser]
    for i, color in enumerate("wb"):
        times = [t for j, t in enumerate(g.get("times", [])) if (j + 1) % 2 == i]
        if len(times) >= 15:
            mean = statistics.mean(times)
            if 1 <= mean <= 15 and statistics.pstdev(times) / mean < 0.12:
                flags.append(names[color])  # a hint for a human to check, not proof
    f = FIELD.get(g["tc"], "elo")
    past_games.append({"id": g["id"], "w": g["white"], "b": g["black"], "winner": winner, "why": why, "tc": g["tc"],
                       "season": time.strftime("%Y-%m"), "at": time.time(), "ranked": g["ranked"], "moves": g["moves"], "quit": quit_name, "flags": flags,
                       "ratings": [users[n.lower()].get(f, 400) for n in (g["white"], g["black"])]})
    keep_history()


def standings():
    table, met = {}, {}
    for r in past_games:
        if r["season"] != time.strftime("%Y-%m") or len(r["moves"]) < 4 or not r.get("ranked", True):
            continue
        key = frozenset((r["w"], r["b"]))
        met[key] = met.get(key, 0) + 1
        if met[key] > 3:  # only three games per opponent count, to stop point farming
            continue
        for name, color in ((r["w"], "w"), (r["b"], "b")):
            row = table.setdefault(name, [name, 0, 0])
            row[1] += 3 if r["winner"] == color else 1 if r["winner"] is None else 0
            row[2] += 1
    return sorted(table.values(), key=lambda x: (-x[1], x[2]))


def points(name):
    return next((r[1] for r in standings() if r[0] == name), 0)


def season(me, d):
    code = "S" + time.strftime("%y%m")
    cup = tours.setdefault(code, {"code": code, "host": None, "size": 8, "tc": 600, "players": [],
                                  "rounds": [], "status": "open", "champion": None})
    return {"season": time.strftime("%B %Y"), "table": standings()[:20], "points": points(me), "cup": cup}


def club(me, d):
    act, name = d.get("action"), str(d.get("name", "")).strip()[:20]
    c = clubs.get(name.lower())
    if act == "create":
        if c or not re.fullmatch(r"[\w ]{3,20}", name):
            return {"error": "Pick another club name (3 to 20 letters or numbers)."}
        clubs[name.lower()] = {"name": name, "owner": me, "members": [me], "invites": []}
    elif act == "invite":
        u = users.get(str(d.get("who", "")).strip().lower())
        if not c or me not in c["members"] or not u:
            return {"error": "No player with that name."}
        if u["name"] not in c["members"] + c["invites"]:
            c["invites"].append(u["name"])
    elif act in ("accept", "decline") and c and me in c["invites"]:
        c["invites"].remove(me)
        if act == "accept":
            c["members"].append(me)
    elif act == "leave" and c and me in c["members"]:
        c["members"].remove(me)
        if not c["members"]:
            del clubs[name.lower()]
        elif c["owner"] == me:
            c["owner"] = c["members"][0]
    save(os.path.join(HERE, "clubs.json"), clubs)
    ranking = [[c["name"], round(sum(users[m.lower()].get("elo", 400) for m in c["members"]) / len(c["members"])),
                len(c["members"])] for c in clubs.values()]
    return {"mine": [c for c in clubs.values() if me in c["members"]],
            "invites": [c["name"] for c in clubs.values() if me in c["invites"]],
            "ranking": sorted(ranking, key=lambda x: -x[1])[:20]}


def profile(name):
    u = users[name.lower()]
    name = u["name"]
    games_played = [r for r in past_games if name in (r["w"], r["b"])]
    quits = sum(r["quit"] == name for r in games_played)
    entered = [t for t in tours.values() if name in t["players"] and t["status"] != "open"]
    badges = [b for b, ok in (("🏆 Champion", u.get("trophies")), ("🎖️ Veteran", len(games_played) >= 25),
                              ("🤝 Good sport", len(games_played) >= 10 and not quits)) if ok]
    return {"games": len(games_played), "quits": quits,
            "sport": round(100 * (1 - quits / len(games_played))) if games_played else 100,
            "tournaments": len(entered), "trophies": u.get("trophies", 0), "titles": u.get("titles", []), "badges": badges}


def compare(me, other):
    other = users[other.lower()]["name"]
    head = [0, 0, 0]
    for r in past_games:
        if {r["w"], r["b"]} == {me, other}:
            mine = "w" if r["w"] == me else "b"
            head[2 if r["winner"] is None else 0 if r["winner"] == mine else 1] += 1
    series = {f: [[r["ratings"][0 if r["w"] == n else 1] for r in past_games
                   if n in (r["w"], r["b"]) and FIELD.get(r["tc"], "elo") == f][-20:] for n in (me, other)]
              for f in ("elo", "blitz")}
    return {"head": head, "series": series}


def report(me, d):
    r = next((r for r in reversed(past_games) if r["id"] == d.get("game") and me in (r["w"], r["b"])), None)
    if not r:
        return {"error": "Only a finished game you played can be reported."}
    if me not in r.setdefault("reports", []):
        r["reports"].append(me)
        keep_history()
    return {"ok": True}


social = load_json("social.json", {"posts": [], "follows": {}})


def community(me, path, d):
    text = str(d.get("text", "")).strip()[:300]
    posts, follows = social["posts"], social["follows"]
    mine = follows.setdefault(me, [])
    post = next((p for p in posts if p["id"] == d.get("id")), None)
    if path == "/api/post":
        if not text:
            return {"error": "Write something first."}
        if any(p["by"] == me and time.time() - p["at"] < 10 for p in posts[-20:]):
            return {"error": "Wait a few seconds before posting again."}
        moves = d.get("moves")
        moves = [str(m)[:8] for m in moves[:400]] if isinstance(moves, list) else []
        posts.append({"id": secrets.token_hex(4), "by": me, "at": time.time(), "text": text, "moves": moves, "comments": []})
        del posts[:-200]
    elif path == "/api/comment" and post and text:
        post["comments"] = post["comments"][-49:] + [[me, text]]
    elif path == "/api/delpost" and post and post["by"] == me:
        posts.remove(post)
    elif path == "/api/follow":
        u = users.get(str(d.get("name", "")).lower())
        if u and u["name"] != me:
            mine.remove(u["name"]) if u["name"] in mine else mine.append(u["name"])
    save(os.path.join(HERE, "social.json"), social)
    return {"posts": posts[::-1][:30], "following": mine, "followers": sum(me in f for f in follows.values())}




FIELD = {60: "bullet", 180: "blitz"}


def rate(name, other, score, tc=600):
    f = FIELD.get(tc, "elo")
    u = users[name.lower()]
    mine = u.get(f, 400)
    u[f] = round(mine + 32 * (score - 1 / (1 + 10 ** ((other - mine) / 400))))
    save(USERS_FILE, users)


def finish(g, winner, text):
    if g["over"]:
        return
    g["over"], g["winner"] = text, winner
    if g["black"] and g["ranked"]:
        w, b = g["white"], g["black"]
        rw, rb = users[w.lower()].get(FIELD.get(g["tc"], "elo"), 400), users[b.lower()].get(FIELD.get(g["tc"], "elo"), 400)
        score = {"w": 1, "b": 0, None: 0.5}[winner]
        rate(w, rb, score, g["tc"])
        rate(b, rw, 1 - score, g["tc"])
    if g["room"].startswith("T:") and g["black"]:
        code, r, i = g["room"][2:].split(":")
        pair = tours[code]["rounds"][int(r)][int(i)]
        if winner and not pair[2]:  # a drawn knockout match is played again
            pair[2] = g["white"] if winner == "w" else g["black"]
            advance(tours[code])
    if g["black"]:
        archive(g, winner, text)


def tick(g):
    now = time.time()
    if g["black"] and not g["over"] and g["tc"]:
        i = len(g["moves"]) % 2
        g["clock"][i] -= now - g["stamp"]
        if g["clock"][i] <= 0:
            g["clock"][i] = 0
            finish(g, "bw"[i], ("White", "Black")[i] + " ran out of time.")
    g["stamp"] = now


def hash_pw(pw, salt):
    return hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), 200_000).hex()


def new_game(white, tc, inc, room, ranked, now):
    gid = secrets.token_hex(4)
    games[gid] = {"id": gid, "white": white, "black": None, "moves": [], "over": None, "seen": now, "born": now,
                  "tc": tc, "clock": [tc, tc], "stamp": now, "draws": set(), "room": room, "inc": inc,
                  "pos": START, "keys": [START], "quiet": 0, "ranked": ranked}
    return gid


def friends_api(me, d):
    act = d.get("action")
    u = users.get(str(d.get("name", "")).strip().lower())
    name = u["name"] if u and u["name"] != me else None
    friends, asks = social.setdefault("friends", {}), social.setdefault("requests", {})
    if act == "request" and not name:
        return {"error": "No player with that name."}
    if act == "dismiss":
        invites.pop(me, None)
    if name:
        if act == "request" and name not in friends.get(me, []):
            if name in asks.get(me, []):
                act = "accept"
            elif me not in asks.setdefault(name, []):
                asks[name].append(me)
        if act in ("accept", "decline") and name in asks.get(me, []):
            asks[me].remove(name)
            if act == "accept":
                for a, b in ((me, name), (name, me)):
                    if b not in friends.setdefault(a, []):
                        friends[a].append(b)
        elif act == "remove":
            for a, b in ((me, name), (name, me)):
                if b in friends.get(a, []):
                    friends[a].remove(b)
        elif act == "invite" and name in friends.get(me, []):
            invites[name] = {"from": me, "code": str(d.get("code", ""))[:12], "at": time.time()}
        if act in ("request", "accept", "decline", "remove"):
            save("social.json", social)
    recent = []
    for r in reversed(past_games):
        other = r["b"] if r["w"] == me else r["w"] if r["b"] == me else None
        if other and other not in recent:
            recent.append(other)

    def row(n):
        return {"name": n, "online": time.time() - last_seen.get(n, 0) < 45, "elo": users[n.lower()].get("elo", 400)}

    invite = invites.get(me)
    return {"friends": sorted(map(row, friends.get(me, [])), key=lambda x: not x["online"]), "requests": asks.get(me, []),
            "recent": [row(n) for n in recent[:10]], "invite": invite if invite and time.time() - invite["at"] < 300 else None}


def ranking(d):
    period = {"week": 7, "month": 30}.get(d.get("scope"))
    country = str(d.get("country", ""))[:2]
    f = d.get("field") if d.get("field") in ("elo", "blitz", "bullet") else "elo"
    tally, rows = {}, []
    for r in past_games:
        if not r.get("ranked", True) or FIELD.get(r["tc"], "elo") != f or (period and r.get("at", 0) < time.time() - period * 86400):
            continue
        for name, color in ((r["w"], "w"), (r["b"], "b")):
            tally.setdefault(name, [0, 0, 0])[2 if r["winner"] is None else 0 if r["winner"] == color else 1] += 1
    for u in users.values():
        won, lost, drawn = tally.get(u["name"], (0, 0, 0))
        if (country and u.get("country") != country) or (period and not won + lost + drawn):
            continue
        rows.append({"name": u["name"], "country": u.get("country", ""), "rating": u.get(f, 400),
                     "w": won, "l": lost, "d": drawn, "points": 3 * won + drawn})
    return {"rows": sorted(rows, key=lambda x: -x["points" if period else "rating"])[:50]}


def application(environ, start_response):
    """Entry point for web hosts such as PythonAnywhere (WSGI)."""
    method, path = environ["REQUEST_METHOD"], environ.get("PATH_INFO", "/")
    status, kind = "200 OK", "application/json"
    if method == "GET" and path == "/":
        with open(os.path.join(HERE, "index.html"), "rb") as f:
            body, kind = f.read(), "text/html; charset=utf-8"
    elif method == "POST" and path.startswith("/api/"):
        try:
            size = int(environ.get("CONTENT_LENGTH") or 0)
            if not 0 < size <= 10_000:
                raise ValueError
            d = json.loads(environ["wsgi.input"].read(size))
            with lock:
                out = api(path, d)
        except (ValueError, AttributeError, TypeError, KeyError, IndexError):
            status, out = "400 Bad Request", {"error": "Bad request."}
        except Exception:
            traceback.print_exc()
            status, out = "500 Internal Server Error", {"error": "Server error. Try again."}
        body = json.dumps(out).encode()
    else:
        status, body, kind = "404 Not Found", b"Not found", "text/plain"
    start_response(status, [("Content-Type", kind), ("Content-Length", str(len(body))), ("Cache-Control", "no-store")])
    return [body]


def api(path, d):
    if path in ("/api/signup", "/api/login"):
        name, pw = str(d.get("name", "")).strip(), str(d.get("password", ""))
        key = name.lower()
        if path == "/api/signup":
            if not re.fullmatch(r"\w{2,20}", name):
                return {"error": "Use 2 to 20 letters or numbers for your name."}
            if len(pw) < 6:
                return {"error": "Use a password of at least 6 characters."}
            if key in users:
                return {"error": "That name is taken."}
            salt = secrets.token_hex(16)
            users[key] = {"name": name, "joined": time.strftime("%b %d, %Y"), "salt": salt, "hash": hash_pw(pw, salt)}
            save(USERS_FILE, users)
        u = users.get(key)
        recent = [t for t in fails.get(key, []) if time.time() - t < 60]
        if len(recent) >= 5:
            return {"error": "Too many tries. Wait a minute."}
        if not u or not hmac.compare_digest(u["hash"], hash_pw(pw, u["salt"])):
            fails[key] = recent + [time.time()]
            return {"error": "Wrong name or password."}
        token = secrets.token_hex(16)
        sessions[token] = u["name"]
        save(SESS_FILE, sessions)
        return {"token": token, "name": u["name"]}

    me = sessions.get(d.get("token"))
    if not me:
        return {"error": "Please log in again.", "logout": True}
    now = time.time()
    last_seen[me] = now
    if path == "/api/me":
        u = users[me.lower()]
        return {"name": me, "elo": u.get("elo", 400), "blitz": u.get("blitz", 400),
                "bullet": u.get("bullet", 400), "joined": u.get("joined", "-"),
                "bot": u.get("bot", 400), "country": u.get("country", "")}
    if path == "/api/players":
        q = str(d.get("q", "")).lower()[:20]
        f = d.get("field") if d.get("field") in ("elo", "blitz", "bullet") else "elo"
        found = sorted((u for k, u in users.items() if q in k), key=lambda u: -u.get(f, 400))
        return {"players": [{"name": u["name"], "elo": u.get("elo", 400), "blitz": u.get("blitz", 400),
                             "bullet": u.get("bullet", 400), "joined": u.get("joined", "-")} for u in found[:20]]}
    if path == "/api/top":
        top = sorted(users.values(), key=lambda u: -u.get("elo", 400))[:20]
        return {"top": [[u["name"], u.get("elo", 400)] for u in top]}
    if path == "/api/logout":
        sessions.pop(d.get("token"), None)
        save(SESS_FILE, sessions)
        return {}
    if path == "/api/botresult":
        if d.get("score") in (0, 0.5, 1):
            u = users[me.lower()]  # bot games are reported by the phone, so they never touch online ratings
            old, opp = u.get("bot", 400), min(2600, max(250, int(d.get("elo", 250))))
            u["bot"] = round(old + 32 * (d["score"] - 1 / (1 + 10 ** ((opp - old) / 400))))
            save(USERS_FILE, users)
        return {}
    if path == "/api/friends":
        return friends_api(me, d)
    if path == "/api/rank":
        return ranking(d)
    if path == "/api/country":
        if re.fullmatch(r"[A-Z]{2}|", str(d.get("code", ""))):
            users[me.lower()]["country"] = str(d.get("code", ""))
            save(USERS_FILE, users)
        return {"ok": True}
    if path == "/api/tour":
        return tournament(me, d)
    if path == "/api/live":
        return {"games": [{"game": k, "white": g["white"], "black": g["black"]} for k, g in games.items()
                          if g["black"] and not g["over"] and now - g["stamp"] < 120 and (not g["room"] or g["room"].startswith("T:"))][:20]}
    if path == "/api/watch":
        g = games.get(d.get("game"))
        if not g or not g["black"] or (g["room"] and not g["room"].startswith("T:")):
            return {"error": "Game not found."}
        tick(g)
        return {k: g[k] for k in ("white", "black", "moves", "over", "clock", "tc")}
    if path == "/api/season":
        return season(me, d)
    if path == "/api/club":
        return club(me, d)
    if path == "/api/profile":
        return profile(str(d.get("name", me)))
    if path == "/api/compare":
        return compare(me, str(d.get("name", "")))
    if path == "/api/report":
        return report(me, d)
    if path == "/api/history":
        return {"games": [r for r in past_games if me in (r["w"], r["b"])][-15:][::-1]}
    if path in ("/api/feed", "/api/post", "/api/comment", "/api/delpost", "/api/follow"):
        return community(me, path, d)
    tc = d.get("tc") if d.get("tc") in (60, 180, 300, 600, 900) else 0
    inc = d.get("inc") if d.get("inc") in (0, 1, 2, 3, 5, 10) else 0
    if path == "/api/join":
        room = str(d.get("room", ""))[:12]
        if room.startswith("T:"):
            try:
                code, r, i = room[2:].split(":")
                t = tours[code]
                pair = t["rounds"][int(r)][int(i)]
            except (KeyError, IndexError, ValueError):
                return {"error": "Match not found."}
            if me not in pair[:2] or pair[2]:
                return {"error": "That match is not open for you."}
            tc, inc = t["tc"], 0
        elif room:
            custom, extra = d.get("custom_tc"), d.get("custom_inc")
            if isinstance(custom, int) and 30 <= custom <= 7200:
                tc = custom
            if isinstance(extra, int) and 0 <= extra <= 60:
                inc = extra
        tc, ranked = tc or 600, room.startswith("T:") or d.get("ranked") is not False
        gid = opponent(me, tc, inc, room, now, ranked=ranked)
        if gid:
            games[gid]["black"], games[gid]["stamp"] = me, now
            return {"game": gid, "color": "b"}
        return {"game": new_game(me, tc, inc, room, ranked, now), "color": "w"}

    g = games.get(d.get("game"))
    if not g or me not in (g["white"], g["black"]):
        return {"error": "Game not found."}
    tick(g)
    mine = "w" if me == g["white"] else "b"
    g.setdefault("ping", {})[mine] = now
    theirs = "b" if mine == "w" else "w"
    if path == "/api/leave":
        finish(g, theirs, f"{me} resigned or left.")
    elif path == "/api/abort":
        if len(g["moves"]) < 2 and not g["over"]:
            g["over"] = "Game aborted."
    elif path == "/api/result":
        # a player may only report their own loss; a draw needs both
        if d.get("result") == theirs:
            finish(g, theirs, "Checkmate.")
        elif d.get("result") == "d":
            g["draws"].add(me)
            if len(g["draws"]) == 2:
                finish(g, None, "Draw.")
    elif path == "/api/chat":
        if d.get("emote") in (0, 1, 2, 3):
            g["chat"] = [me, d["emote"], g.get("chat", [0, 0, 0])[2] + 1]
    elif path == "/api/rematch":
        if g["over"] and g["black"] and not g["room"].startswith("T:") and not g.get("next"):
            g.setdefault("rematch", set()).add(me)
            if len(g["rematch"]) == 2:
                g["next"] = new_game(g["black"], g["tc"], g["inc"], g["room"], g["ranked"], now)
                games[g["next"]]["black"] = g["white"]
                games[g["next"]]["mt"] = now
    elif path == "/api/move":
        turn = g["white"] if len(g["moves"]) % 2 == 0 else g["black"]
        if g["black"] and not g["over"] and me == turn and d.get("n", len(g["moves"])) == len(g["moves"]):
            m = d.get("move") or {}
            if not play_move(g, m):
                return {"error": "Illegal move.", "moves": g["moves"]}
            if "mt" in g:
                g.setdefault("times", []).append(now - g["mt"])
            g["mt"] = now
            g["draws"].clear()
            g["clock"][len(g["moves"]) % 2] += g.get("inc", 0)
            g["moves"].append({"from": m.get("from"), "to": m.get("to"), "promotion": m.get("promotion")})
            end = result(g)
            if end:
                finish(g, *end)
    if not g["black"]:
        g["seen"] = now
        other = path == "/api/state" and not g["over"] and opponent(me, g["tc"], g["inc"], g["room"], now, d["game"], g["ranked"])
        if other and games[other]["born"] <= g["born"]:
            g["over"] = "Matched."
            games[other]["black"], games[other]["stamp"] = me, now
            return {"moved": other, "color": "b"}
    out = {k: g[k] for k in ("white", "black", "moves", "over", "clock", "tc")}
    out["winner"], out["offer"] = g.get("winner"), list(g["draws"])
    out["chat"] = g.get("chat")
    out["online"] = now - g.get("ping", {}).get("b" if mine == "w" else "w", 0) < 8
    out["rematch"], out["ranked"] = list(g.get("rematch", ())), g["ranked"]
    if g.get("next"):
        out["next"] = {"game": g["next"], "color": "w" if games[g["next"]]["white"] == me else "b"}
    return out


class Handler(BaseHTTPRequestHandler):
    def send(self, body, kind):
        self.send_response(200)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path != "/":
            return self.send_error(404)
        with open(os.path.join(HERE, "index.html"), "rb") as f:
            self.send(f.read(), "text/html; charset=utf-8")

    def do_POST(self):
        try:
            size = int(self.headers.get("Content-Length", 0))
            if size > 10_000:
                return self.send_error(413)
            d = json.loads(self.rfile.read(size))
            with lock:
                out = api(self.path, d)
        except (ValueError, AttributeError, TypeError, KeyError, IndexError):
            return self.send_error(400)
        self.send(json.dumps(out).encode(), "application/json")

    def log_message(self, *args):
        pass


if __name__ != "server" and not os.environ.get("CHESS_TEST"):
    print("Chess running at http://localhost:8000")
    ThreadingHTTPServer(("0.0.0.0", int(os.environ.get("PORT", 8000))), Handler).serve_forever()
