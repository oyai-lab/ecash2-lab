from math import comb

from . import bls
from .core import H, Refused, Silent, check_epoch, head_seed, lot_bound, node_key, signer_places, verifier_places
from .miss import SILENT_KINDS

def _on(P):
    if not getattr(P, "stall_redraw", False):
        raise Refused("stall_redraw is off")

def table_epoch(P, roster, head: dict, r: int) -> int:

    return check_epoch(P, roster, head) + r

def table(P, roster, head: dict, r: int) -> tuple:

    if r == 0:
        return list(signer_places(P, roster, head))[:P.m], list(verifier_places(P, roster, head))
    _on(P)
    if type(r) is not int or not 1 <= r <= P.stall_redraws:
        raise Refused(f"stall_redraw: redraw {r} not allowed (1 to {P.stall_redraws})")
    er = table_epoch(P, roster, head, r)
    if er > roster.current():
        raise Refused(f"stall_redraw: epoch {er} has not begun; the earlier table's epoch is not over")
    try:
        rnd = roster.rand(er)
    except Refused:
        rnd = b""
    seed = H("stall-redraw", head_seed(P, head, roster), r, er, rnd)
    pool, lot, where = None, None, ()
    if getattr(P, "tier_pools", False):
        tp = getattr(roster, "tier_pools", None)
        if tp is None:
            raise Refused("tier_pools: no tier pools attached to the roster")
        lot = lot_bound(P, roster, head) if getattr(P, "pool_by_lot", False) else None
        t, i, pool = tp.pool_for(P, roster, head, er, seed, lot)
        where = (("pool", t, i),)
    key = ("stall-redraw", seed, er) + where
    hit = roster._ranked.get(key)
    if hit is None:
        if len(roster.epochs[er]) < P.m + P.v:
            raise Refused(f"stall_redraw: roster of epoch {er} too small for {P.m} + {P.v} places")
        out = []
        if pool is not None:
            walk = roster.draw_iter("stall-redraw", seed, er, lot_before=lot, within=pool,
                                    inside=getattr(P, "pool_inside", False))
        else:
            walk = None
        if getattr(P, "distinct_nodes", False):
            reg = roster.bls[er] if er < len(roster.bls) else {}
            nodes, blss = set(), set()
            for s in (walk if walk is not None else roster.draw_iter("stall-redraw", seed, er)):
                if pool is not None and s not in pool:
                    continue
                k, b = node_key(roster, er, s), reg.get(s)
                if k is None or k.lower() in nodes or (b is not None and b in blss):
                    continue
                nodes.add(k.lower())
                if b is not None:
                    blss.add(b)
                out.append(s)
                if len(out) >= P.m + P.v:
                    break
        elif walk is not None:
            for s in walk:
                if s in pool:
                    out.append(s)
                    if len(out) >= P.m + P.v:
                        break
        else:
            out = roster.draw("stall-redraw", seed, er, P.m + P.v)
        if len(out) < P.m + P.v:
            raise Refused(f"stall_redraw: too few distinct nodes in epoch {er}")
        hit = roster._ranked[key] = tuple(out)
    return list(hit[:P.m]), list(hit[P.m:P.m + P.v])

def stmt_msg(head: dict, r: int, digest: "bytes | None") -> bytes:

    return H("stall-stmt", head["account"], head["index"], head.get("round"), head["epoch"], r,
             digest if digest is not None else b"none")

def sign_stmt(checker, head: dict, r: int, digest: "bytes | None") -> bytes:

    P, R = checker.P, checker.roster
    _on(P)
    if checker.behavior in SILENT_KINDS:
        raise Silent(checker.seat)
    if checker.behavior != "rotten" and checker.seat not in table(P, R, head, r - 1)[0]:
        raise Refused("stall_redraw: not a signer of the earlier table")
    if checker.behavior != "rotten":
        checker.mem.note(stated_key(head, r - 1), digest if digest is not None else b"none", b"")
    return bls.sign(checker.bsk_for(table_epoch(P, R, head, r - 1)), stmt_msg(head, r, digest))

def stated_key(head: dict, t: int) -> bytes:

    return H("stall-stated", head["account"], head["index"], t)

def stated_refuses(checker, head: dict, t: int, digest: bytes) -> "str | None":

    got = checker.mem.noted(stated_key(head, t))
    if got is None or got[0] == digest:
        return None
    return "stall_redraw: this seat gave a stall statement naming " + \
        ("no body" if got[0] == b"none" else "another body") + " for this head on this table"

def allowed(P, roster, head: dict, r: int, stmts: dict) -> "bytes | None":

    _on(P)
    table(P, roster, head, r)
    good, counts = set(), {}
    for s, (d, _sig) in verified(P, roster, head, r, stmts).items():
        good.add(s)
        if d is not None:
            counts[d] = counts.get(d, 0) + 1
    unseen = P.m - len(good)
    f = rotten(P)
    if any(c >= P.n for c in counts.values()):
        raise Refused("stall_redraw: the earlier table certified a body; nothing to redraw")
    if unseen + f >= P.n:
        raise Refused(f"stall_redraw: {len(good)} stall statements, {unseen} unseen and up to {f} rotten: another "
                      f"body could still be certified on the earlier table; the payment waits")
    could = sorted(d for d, c in counts.items() if c + unseen + f >= P.n)
    if len(could) > 1:
        raise Refused("stall_redraw: two bodies could still be certified on the earlier table")
    return could[0] if could else None

def verified(P, roster, head: dict, r: int, stmts: dict) -> dict:

    prev = table(P, roster, head, r - 1)[0]
    ep = table_epoch(P, roster, head, r - 1)
    out = {}
    for s, item in (stmts or {}).items():
        try:
            d, sig = item
        except (ValueError, TypeError):
            continue
        if s not in prev or s in out or not (d is None or isinstance(d, bytes)):
            continue
        pk = roster.bls_key(ep, s)
        try:
            if pk is None or not bls.verify(pk, stmt_msg(head, r, d), bytes.fromhex(sig)):
                continue
        except (ValueError, TypeError):
            continue
        out[s] = (d, sig)
    return out

def rotten(P) -> int:

    return P.stall_rotten if P.stall_rotten >= 0 else max(0, 2 * P.n - P.m - 1)

def mark(P, roster, head: dict, r: int, bound: "bytes | None", stmts: "dict | None" = None) -> dict:

    _on(P)
    table(P, roster, head, r)
    kept = verified(P, roster, head, r, stmts) if stmts else {}
    key = (head["account"], head["index"])
    with roster.burn_lock:
        book = roster.__dict__.setdefault("seed_slots", {})
        got = book.get(key)
        if got is not None and not isinstance(got, dict):
            raise Refused("stall_redraw: the slot already holds a certificate; nothing to redraw")
        if isinstance(got, dict) and (got["cert"] is not None or (got["bound"] not in (None, bound))):
            raise Refused("stall_redraw: the slot was already redrawn to another body")
        se = table_epoch(P, roster, head, r - 1)
        trans = dict(got.get("trans", {})) if isinstance(got, dict) else {}
        if isinstance(got, dict) and not trans and got.get("stmts"):
            trans[got["redraw"]] = {"stmts": got["stmts"], "stmt_epoch": got.get("stmt_epoch")}
        if kept or r not in trans:
            trans[r] = {"stmts": kept, "stmt_epoch": se}
        m = {"redraw": r, "bound": bound, "cert": None, "epoch": table_epoch(P, roster, head, r), "stmts": kept,
             "stmt_epoch": se, "trans": trans}
        book[key] = m
        return m

def conflicts(stmts: dict, signed: dict) -> list:

    return sorted(s for s, (d, _sig) in stmts.items() if s in signed and signed[s] != d)

def toll_split(P, roster, e: int, bodies: list, juries: "dict | None") -> dict:

    from .misstally import penalized
    if juries is None:
        raise Refused("toll_by_jury: the bodies' signers and approvers are needed")
    pen = penalized(P, roster, e) if getattr(P, "miss_tally", False) else set()
    nodes = getattr(P, "distinct_nodes", False)
    res = {"total": 0, "fund": 0, "shares": {}, "left_out": []}
    for b in bodies:
        k = (b["new_head"]["account"], b["new_head"]["index"])
        if k not in juries:
            raise Refused(f"toll_by_jury: no jury record for {k}")
        fee = b["fee"]
        fund = int(fee * P.toll_fund_share)
        units = sorted({(node_key(roster, e, s) if nodes else s) for s in juries[k]} - {None} - pen)
        q = (fee - fund) // len(units) if units else 0
        for u in units:
            res["shares"][u] = res["shares"].get(u, 0) + q
        res["total"] += fee
        res["fund"] += fee - q * len(units)
    return res

def stall_odds(m: int, n: int, avail: float) -> float:

    return sum(comb(m, k) * avail ** k * (1 - avail) ** (m - k) for k in range(n))
