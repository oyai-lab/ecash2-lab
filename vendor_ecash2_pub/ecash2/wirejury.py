import threading
import time
from concurrent.futures import ThreadPoolExecutor

from .core import H, Refused, Silent, node_count, node_key, wire_msg, wire_epoch_ok

def need(m: int) -> int:

    return 2 * m // 3 + 1

def overlap(m: int) -> int:

    return 2 * need(m) - m

def share(amount: int, m: int) -> int:

    k = overlap(m)
    return -(-amount // k)

def counted(cfg: dict, amount: int) -> int:

    return amount if cfg.get("whole") else share(amount, cfg["m"])

HEAD_REF = {"account": str, "index": int, "beacon": str, "epoch": int}

def head_ref(head: dict) -> dict:

    return {k: head[k] for k in HEAD_REF}

def canon_at(roster, w: dict) -> "dict | None":

    cfg = getattr(roster, "wire_jury", None) or {}
    if not cfg.get("canon") or "at" not in w:
        return None
    at = w["at"]
    if not (isinstance(at, dict) and set(at) == set(HEAD_REF) and
            all(type(at[k]) is t for k, t in HEAD_REF.items())):
        raise Refused("wire_canon: the head the wire names is malformed")
    if at["account"] != w.get("payee"):
        raise Refused("wire_canon: the head the wire names is not the payee's")
    e = w.get("epoch")
    if not (at["index"] >= 0 and 0 <= at["epoch"] and type(e) is int and at["epoch"] <= e):
        raise Refused("wire_canon: the head's number or epoch is out of range")
    return at

def jury_seed(roster, w: dict) -> bytes:
    at = canon_at(roster, w)
    if at is not None:
        return H("wire-canon", at["account"], at["index"], at["beacon"])
    try:
        r = roster.rand(w["epoch"])
    except Exception:
        r = b""
    return H("wire-jury", w["rail"], w["ext_id"], r)

def redraw_of(roster, w: dict) -> "int | None":

    if "redraw" not in w:
        return None
    n, first, e = (getattr(roster, "wire_jury", None) or {}).get("redraw"), w["redraw"], w.get("epoch")
    if not n:
        raise Refused("wire_redraw is off: a redrawn wire record is not taken")
    if type(first) is not int or type(e) is not int or not (0 <= first < e <= first + n):
        raise Refused(f"wire_redraw: a redraw names its first epoch before its own, at most {n} before")
    return first

def first_record(w: dict) -> dict:

    w0 = {k: v for k, v in w.items() if k != "redraw"}
    w0["epoch"] = w["redraw"]
    return w0

def jury(roster, w: dict) -> list:

    cfg = roster.wire_jury
    if not wire_epoch_ok(roster, w, True):
        raise Refused("wire names an epoch that does not exist")
    if redraw_of(roster, w) is not None:
        e = w["epoch"]
        try:
            r = roster.rand(e)
        except Exception:
            r = b""
        seed = H("wire-redraw", jury_seed(roster, first_record(w)), e, r)
        if cfg.get("tier"):
            js = _tier_seats(roster, cfg, seed, e, "wire-redraw")
        else:
            js = roster.draw("wire-redraw", seed, e, cfg["m"])
        if len(js) < cfg["m"]:
            raise Refused(f"roster of epoch {e} too small for a wire jury of {cfg['m']}")
        return js
    at = canon_at(roster, w)
    e = w["epoch"] if at is None else at["epoch"]
    tag = "wire-jury" if at is None else "wire-canon"
    if cfg.get("tier"):
        js = tier_jury(roster, w, cfg, e, tag)
    else:
        js = roster.draw(tag, jury_seed(roster, w), e, cfg["m"])
    if len(js) < cfg["m"]:
        raise Refused(f"roster of epoch {e} too small for a wire jury of {cfg['m']}")
    return js

def tier_jury(roster, w: dict, cfg: dict, e=None, tag="wire-jury") -> list:

    e = w["epoch"] if e is None else e
    return _tier_seats(roster, cfg, jury_seed(roster, w), e, tag)

def _tier_seats(roster, cfg: dict, seed: bytes, e: int, tag: str) -> list:
    tp = getattr(roster, "tier_pools", None)
    if tp is None:
        raise Refused("wire_tier: no tier pools attached to the roster")
    t = cfg["tier"]
    if t not in {lv.name for lv in tp.levels}:
        raise Refused(f"wire_tier: no level named {t}")
    pools = tp.layout(roster, e)["pools"][t]
    if not pools:
        raise Refused(f"wire_tier: tier {t} has no pool in epoch {e}")
    pool = pools[int.from_bytes(H("tier-pool-pick", seed)[:8], "big") % len(pools)]
    if len(pool) < cfg["m"]:
        raise Refused(f"wire_tier: a pool of {len(pool)} seats cannot staff a wire jury of {cfg['m']}")
    js = []
    for s in roster.draw_iter(tag, seed, e, within=pool):
        js.append(s)
        if len(js) >= cfg["m"]:
            break
    return js

def jury_check(roster, w: dict, quorum: dict) -> "str | None":

    cfg = roster.wire_jury
    amt = w.get("amount")
    if type(amt) is not int or amt < 0:
        return "wire amount malformed"
    try:
        why = over_cap(roster, w)
    except Refused as x:
        return x.why if hasattr(x, "why") else str(x)
    if why:
        return why
    try:
        js = set(jury(roster, w))
    except Refused as x:
        return x.why if hasattr(x, "why") else str(x)
    e, msg, good = w["epoch"], wire_msg(w), []
    for seat, sig in (quorum or {}).items():
        if seat not in js or not isinstance(sig, str):
            continue
        vk = roster.key(e, seat)
        if vk is None:
            continue
        try:
            vk.verify(msg, bytes.fromhex(sig))
            good.append(seat)
        except Exception:
            continue
    got = node_count(roster, e, good) if cfg["distinct"] else len(good)
    if got < need(cfg["m"]):
        return f"wire has {got} jury signatures of the {need(cfg['m'])} needed of {cfg['m']}"
    return None

def sign_record(checker, w: dict) -> str:

    roster, cfg = checker.roster, checker.roster.wire_jury
    checker.calls += 1
    if checker.behavior == "silent":
        raise Silent(checker.seat)
    if checker.behavior == "honest":
        if checker.seat not in jury(roster, w):
            raise Refused("not on this wire's jury")
        if over_cap(roster, w):
            raise Refused("wire above the cap on one wire")
        if "redraw" in w and w.get("epoch") != roster.current():
            raise Refused("wire_redraw: a redrawn wire is signed only in its own epoch")
        if getattr(checker.P, "sign_epoch", False) and w.get("epoch") != roster.current():

            raise Refused("wire names an epoch other than now (sign_epoch)")
        if cfg.get("canon"):
            at, kept = canon_at(roster, w), getattr(roster, "account_beacon", {}).get(w.get("payee"))
            if at is None and kept is not None:
                raise Refused("wire_canon: a wire into an opened account names its head")
            if at is not None and kept is not None and at["beacon"] != kept:
                raise Refused("wire_canon: the head names another seed than the account was issued")
    if checker.behavior == "honest" and cfg.get("echo") is not None:
        _echo(checker, w, cfg["echo"])
    if cfg["count"]:
        e = roster.current()
        with roster.lock:
            box = roster.__dict__.setdefault("wire_signed", {})
            have, ws = box.get((e, checker.seat), (0, []))
            if any(x.get("ext_id") == w["ext_id"] and x.get("rail") == w["rail"] for x in ws):
                return checker.sk.sign(wire_msg(w)).signature.hex()
            c = counted(cfg, w["amount"])
            if checker.behavior == "honest" and have + c > roster.stake.get(checker.seat, 0):
                raise Refused("this node's share of its wires this epoch would pass its stake")
            box[(e, checker.seat)] = (have + c, ws + [dict(w)])
    return checker.sk.sign(wire_msg(w)).signature.hex()

def over_stake(roster, e: int) -> dict:

    out = {}
    for (ee, seat), (have, _) in getattr(roster, "wire_signed", {}).items():
        if ee == e and have > roster.stake.get(seat, 0):
            out[seat] = (have, roster.stake.get(seat, 0))
    return out

def cap_from_stakes(roster, e: int, m: int) -> int:

    st = sorted(roster.stake.get(s, 0) for s in roster.epochs[e])
    return sum(st[:need(m)])

def s86(roster, w: dict) -> int:

    js = jury(roster, w)
    return sum(sorted(roster.stake.get(s, 0) for s in js)[:overlap(roster.wire_jury["m"])])

def s86_floor(roster, e: int, m: int) -> int:

    st = sorted(roster.stake.get(s, 0) for s in roster.epochs[e])
    return sum(st[:overlap(m)])

def over_cap(roster, w: dict) -> "str | None":

    cfg = roster.wire_jury
    amt = w["amount"]
    if cfg.get("cap") and amt > cfg["cap"]:
        return f"wire of {amt} above the cap on one wire"
    if cfg.get("cap_stakes") and cfg.get("cap86"):
        c = s86(roster, w)
        if amt >= c:
            return f"wire of {amt} not below S_86 of its jury"
        return None
    cap = cap_of(roster, w)
    if cap and amt > cap:
        return f"wire of {amt} above the cap on one wire"
    return None

def cap_of(roster, w: dict) -> int:

    cfg = roster.wire_jury
    cap = cfg.get("cap")
    if cfg.get("cap_stakes"):
        at = canon_at(roster, w) if "at" in w else None
        e = w.get("epoch") if at is None else at["epoch"]
        if not (isinstance(e, int) and 0 <= e < len(roster.epochs)):
            return cap
        c = cap_from_stakes(roster, e, cfg["m"])
        cap = min(cap, c) if cap else c
    return cap

_ECHO = threading.Lock()

def _slot(w: dict) -> tuple:
    return (w.get("rail"), w.get("ext_id"))

def _slots(roster, w: dict) -> list:

    out = [_slot(w)]
    cfg = getattr(roster, "wire_jury", None) or {}
    if cfg.get("head_once") and cfg.get("canon") and isinstance(w.get("at"), dict):
        at = w["at"]
        out.append(("head", at.get("account"), at.get("index"), at.get("beacon")))
    return out

def echo_in(checker, w: dict, d: "bytes | None" = None) -> None:

    if checker.behavior != "honest":
        return
    d = echo_digest(checker.roster, w) if d is None else d
    with _ECHO:
        for k in _slots(checker.roster, w):
            held = checker.__dict__.setdefault("wire_echo", {}).setdefault(k, {})
            if d not in held and len(held) < 4:
                held[d] = w

def echo_digest(roster, w: dict) -> bytes:

    if (getattr(roster, "wire_jury", None) or {}).get("redraw"):
        return H("wire-echo-r", wire_msg({k: v for k, v in w.items() if k not in ("epoch", "redraw")}))
    return H("wire-echo", wire_msg(w))

def _echo(checker, w: dict, wait: float) -> None:
    d, ks = echo_digest(checker.roster, w), _slots(checker.roster, w)
    with _ECHO:
        mine = checker.__dict__.setdefault("wire_signed_ids", {})
        if any(mine.get(k) not in (None, d) for k in ks):
            raise Refused("rule E (wire): this seat signed another record of this transfer or at this head")
    echo_in(checker, w, d)
    cs = getattr(checker.net, "checkers", {}) if checker.net is not None else {}
    sent = 0
    for s in jury(checker.roster, w):
        c = cs.get(s) if s != checker.seat else None
        if c is not None:
            echo_in(c, w, d)
            sent += 1
    checker.wire_echo_sent = getattr(checker, "wire_echo_sent", 0) + sent
    if wait > 0:
        time.sleep(wait)
    with _ECHO:
        held = checker.__dict__.get("wire_echo", {})
        if any(x != d for k in ks for x in held.get(k, {})):
            raise Refused("rule E (wire): another record of this transfer or at this head is held; this seat signs neither")
        if any(checker.wire_signed_ids.get(k) not in (None, d) for k in ks):
            raise Refused("rule E (wire): this seat signed another record of this transfer or at this head")
        for k in ks:
            checker.wire_signed_ids[k] = d

def sign_parallel(checkers: dict, seats: list, w: dict) -> dict:

    out, lock = {}, threading.Lock()

    def one(s):
        try:
            sig = sign_record(checkers[s], w)
        except (Refused, Silent):
            return
        with lock:
            out[s] = sig
    with ThreadPoolExecutor(max_workers=max(1, min(len(seats), 256))) as ex:
        list(ex.map(one, seats))
    return out

def paid_seats(roster, w: dict, quorum: dict) -> list:

    js, e, msg, out = jury(roster, w), w["epoch"], wire_msg(w), []
    for seat in js:
        sig = (quorum or {}).get(seat)
        vk = roster.key(e, seat) if isinstance(sig, str) else None
        if vk is None:
            continue
        try:
            vk.verify(msg, bytes.fromhex(sig))
            out.append(seat)
        except Exception:
            continue
    return out
