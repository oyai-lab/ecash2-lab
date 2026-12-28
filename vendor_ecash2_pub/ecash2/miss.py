import statistics

from . import bls
from .core import H, Refused, Silent, at_epoch, canon, check_epoch, node_key, signer_places, verifier_places

SILENT_KINDS = ("silent", "lie_skip", "forge_skip", "malformed_skip", "nested_skip")

def table(P, roster, head: dict) -> list:

    return list(signer_places(P, roster, head)) + list(verifier_places(P, roster, head))

def miss_msg(head: dict, absent: list) -> bytes:
    return H("miss", head["account"], head["index"], head.get("round"), sorted(absent))

def miss_signed(P, head: dict, absent: list, es=None) -> bytes:

    return at_epoch(miss_msg(head, absent), es) if getattr(P, "sign_epoch", False) else miss_msg(head, absent)

def miss_epoch_ok(P, roster, head: dict, es) -> bool:

    return type(es) is int and check_epoch(P, roster, head) <= es <= roster.current()

def answers(net, seat: str) -> bool:

    c = net.checkers.get(seat)
    return c is not None and c.behavior not in SILENT_KINDS

def sign(checker, head: dict, absent: list, es=None) -> bytes:

    P, r = checker.P, checker.roster
    if checker.behavior in SILENT_KINDS:
        raise Silent(checker.seat)
    e = check_epoch(P, r, head)
    if checker.behavior != "rotten":
        t = table(P, r, head)
        if checker.seat not in t or checker.seat in absent or not set(absent) <= set(t):
            raise Refused("miss: not a seat of this table, or a listed seat is not")
        if any(answers(checker.net, s) for s in absent):
            raise Refused("miss: a listed seat answers")
        if getattr(P, "sign_epoch", False) and es != r.current():
            raise Refused("miss: names an epoch of signing other than now (sign_epoch)")
    return bls.sign(checker.bsk_for(e), miss_signed(P, head, absent, es))

def report(lab, head: dict, absent=None) -> "dict | None":

    P, r, net = lab.P, lab.roster, lab.net
    t = table(P, r, head)
    absent = sorted(s for s in t if not answers(net, s)) if absent is None else sorted(set(absent))
    if not absent:
        return None
    reporters, sigs = [], []
    es = r.current() if getattr(P, "sign_epoch", False) else None
    for s in t:
        if s in absent:
            continue
        try:
            sigs.append(sign(net.checkers[s], head, absent, es))
            reporters.append(s)
        except (Refused, Silent):
            continue
    if not sigs:
        return None
    rec = {"account": head["account"], "index": head["index"], "round": head.get("round"), "epoch": head["epoch"],
           "absent": absent, "reporters": reporters, "sig": bls.aggregate(sigs).hex()}
    if es is not None:
        rec["es"] = es
    return rec

def record_ok(P, roster, rec, head: dict) -> "str | None":

    try:
        if (rec["account"], rec["index"], rec["round"], rec["epoch"]) != \
                (head["account"], head["index"], head.get("round"), head["epoch"]):
            return "miss: not this slot"
        t = table(P, roster, head)
        absent, rep = rec["absent"], rec["reporters"]
        if not (isinstance(absent, list) and isinstance(rep, list) and absent and absent == sorted(set(absent))):
            return "miss: malformed lists"
        if len(set(rep)) != len(rep) or set(rep) & set(absent) or not (set(rep) | set(absent)) <= set(t):
            return "miss: a reporter twice, absent, or off the table"
        if 2 * len(rep) <= len(t):
            return f"miss: {len(rep)} of {len(t)} seats report it, not most"
        e = check_epoch(P, roster, head)
        pks = [roster.bls_key(e, s) for s in rep]
        if any(k is None for k in pks):
            return "miss: a reporter has no key"
        es = rec.get("es") if getattr(P, "sign_epoch", False) else None
        if getattr(P, "sign_epoch", False) and not miss_epoch_ok(P, roster, head, es):
            return "miss: names no epoch of signing it may (sign_epoch)"
        if not bls.fast_aggregate_verify(pks, miss_signed(P, head, absent, es), bytes.fromhex(rec["sig"])):
            return "miss: the folded signature fails"
    except (KeyError, TypeError, ValueError, Refused) as x:
        return f"miss: {getattr(x, 'why', x)}"
    return None

def record_bytes(rec: dict) -> dict:

    t = len(rec["absent"]) + len(rec["reporters"])
    es = 4 if "es" in rec else 0
    return {"lab": len(canon(rec)), "packed": 32 + len(rec["absent"]) + (t + 7) // 8 + 96 + es}

def stalled(P, roster, head: dict, absent) -> bool:

    a = set(absent)
    sp = list(signer_places(P, roster, head))[:P.m]
    vp = list(verifier_places(P, roster, head))
    return len(a & set(sp)) > P.m - P.n or len(a & set(vp)) > P.v - P.u

class MissBook:

    def __init__(self):
        self.counts: dict = {}
        self.seen: dict = {}
        self.refused: list = []

    def fold(self, P, roster, items) -> int:

        n = 0
        for rec, head in items:
            why = record_ok(P, roster, rec, head)
            if why:
                self.refused.append(why)
                continue
            e = head["epoch"]
            done = self.seen.setdefault((rec["account"], rec["index"]), set())
            keys = {node_key(roster, e, s) if getattr(P, "distinct_nodes", False) else s for s in rec["absent"]}
            new = keys - done
            if not new:
                self.refused.append("miss: every seat it names is already counted for this slot")
                continue
            done |= new
            if stalled(P, roster, head, rec["absent"]):
                self.__dict__.setdefault("stalls", {}).setdefault(e, {}).setdefault(
                    (rec["account"], rec["index"]), set()).update(keys)
            row = self.counts.setdefault(e, {})
            for k in new:
                row[k] = row.get(k, 0) + 1
            n += 1
        return n

    def removals(self, P, roster, e: int) -> list:

        row = self.counts.get(e, {})
        seats = list(roster.epochs[e])
        if getattr(P, "miss_per_seat", False):
            return self._removals_per_seat(P, roster, e, row, seats)
        keys = sorted({node_key(roster, e, s) if getattr(P, "distinct_nodes", False) else s for s in seats})
        med = statistics.median([row.get(k, 0) for k in keys]) if keys else 0
        bar = max(P.miss_min, P.miss_factor * (med + 1))
        out = {k for k in keys if row.get(k, 0) >= bar}
        if getattr(P, "distinct_nodes", False):
            return sorted(s for s in seats if node_key(roster, e, s) in out)
        return sorted(out)

    @staticmethod
    def _removals_per_seat(P, roster, e: int, row: dict, seats: list) -> list:

        from fractions import Fraction
        nodes = getattr(P, "distinct_nodes", False)
        unit = {s: (node_key(roster, e, s) if nodes else s) for s in seats}
        w: dict = {}
        for s in seats:
            w[unit[s]] = w.get(unit[s], 0) + 1
        vals = [Fraction(row.get(unit[s], 0), w[unit[s]]) for s in seats]
        med = statistics.median(vals) if vals else Fraction(0)
        bar = Fraction(P.miss_factor) * (med + 1)
        out = {k for k, wk in w.items()
               if row.get(k, 0) >= P.miss_min * wk and Fraction(row.get(k, 0), wk) >= bar}
        return sorted(s for s in seats if unit[s] in out)
