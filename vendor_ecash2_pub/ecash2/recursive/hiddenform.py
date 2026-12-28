from . import pq as _pq

P_KB = _pq.P_KB
KEYS_H = ("bal_c", "fc_c", "out", "folds", "tags")

def _v8(x) -> bool:
    return isinstance(x, list) and len(x) == 8 and all(type(y) is int and 0 <= y < P_KB for y in x)

def shape_ok(q) -> bool:

    if not (isinstance(q, dict) and set(q) - {"o", "c", "ce", "x"} == {"s", "h", "m", "e"}):
        return False
    if "c" in q and not (type(q["c"]) is int and q["c"] >= 0):
        return False
    if "ce" in q and not (type(q["ce"]) is int and q["ce"] >= 0):
        return False
    if "x" in q and not (q["x"] == 1 and type(q["x"]) is int and q.get("c") == 0):
        return False
    s, h, m, e = q["s"], q["h"], q["m"], q["e"]
    if "o" in q and not (type(m) is int and isinstance(q["o"], list) and len(q["o"]) == m
                         and all(x is None or _v8(x) for x in q["o"])):
        return False
    if not (isinstance(s, list) and len(s) == 17 and all(type(x) is int and 0 <= x < P_KB for x in s) and s[16] == 1):
        return False
    if not (isinstance(h, dict) and set(h) == set(KEYS_H) and _v8(h["bal_c"]) and _v8(h["fc_c"]) and _v8(h["out"])):
        return False
    if not all(isinstance(h[k], list) and len(h[k]) == 2 and all(_v8(x) for x in h[k]) for k in ("folds", "tags")):
        return False
    if type(m) is not int or not 0 <= m <= 2:
        return False
    return isinstance(e, list) and len(e) == 2 - m and all(_v8(x) for x in e)

def fold_slots(nums: list) -> list:

    return [(nums[-18], list(nums[-17:-9])), (nums[-9], list(nums[-8:]))]

def build(p: "_pq.PqStep", nums: list, m: int, tier: "int | None" = None, open_slots=()) -> dict:

    if type(m) is not int or not 0 <= m <= 2:
        raise _pq.PqError("m is 0, 1 or 2")
    slots = fold_slots(nums)
    if any(slots[i][0] != 0 for i in range(m, 2)):
        raise _pq.PqError("a fold slot from m on carries money")
    if any(type(i) is not int or not 0 <= i < m for i in open_slots):
        raise _pq.PqError("an open fold slot is a filled slot below m")
    stmt, _pay, parts = p.statement(nums, tier)
    q = {"s": list(stmt),
         "h": {"bal_c": parts["bal_c"], "fc_c": parts["fc_c"], "out": parts["out"],
               "folds": [list(x) for x in parts["folds"]], "tags": [list(x) for x in parts["tags"]]},
         "m": m, "e": [slots[i][1] for i in range(m, 2)]}
    if open_slots:
        q["o"] = [list(slots[i][1]) if i in open_slots else None for i in range(m)]
    return q

OPEN = "open"

def public(acct: list, beacon: list, index: int, epoch: int, fee: int, h: dict) -> list:

    return (list(acct) + list(beacon) + [index, epoch] + h["bal_c"] + h["fc_c"] + [fee] + h["out"]
            + h["folds"][0] + h["folds"][1] + h["tags"][0] + h["tags"][1])

def check(p: "_pq.PqStep", acct: list, beacon: list, index: int, epoch: int, fee: int, q, n_folds: int,
          credit_notes, tier: "int | None" = None) -> "str | None":

    if not shape_ok(q):
        return "a malformed hidden step part"
    if not (_v8(acct) and _v8(beacon)):
        return "a head without an account or beacon"
    for v in (index, epoch, fee):
        if type(v) is not int or not 0 <= v < P_KB:
            return "a head index, epoch or fee outside the field"
    m, h = q["m"], q["h"]
    if m != n_folds:
        return "the filled fold slots are not the folds the body names"
    for i in range(m, 2):
        if p.note(list(acct), 0, q["e"][i - m]) != h["folds"][i]:
            return "an empty fold slot does not open to zero under this body's account"
    o = q.get("o") or [None] * m
    for i in range(m):
        c = credit_notes[i] if isinstance(credit_notes, (list, tuple)) and i < len(credit_notes) else None
        if c is None:
            return "a filled fold slot without the credited payment's output note (D24)"
        if isinstance(c, tuple) and len(c) == 2 and c[0] == OPEN:
            a = c[1]
            if o[i] is None:
                return "an open-amount fold slot without its opened blinder"
            if type(a) is not int or not 0 < a < 1 << 63:
                return "an open fold amount outside (0, 2**63)"
            if p.note(list(acct), a, o[i]) != h["folds"][i]:
                return "an open fold slot does not open to its amount under this body's account"
            continue
        if o[i] is not None:
            return "a hidden credit's slot opened as an open-amount fold"
        if not _v8(list(c)) or list(c) != h["folds"][i]:
            return "a fold note is not the credited payment's output note (D7)"
    try:
        d_new = p.headdigest(public(acct, beacon, index, epoch, fee, h), tier)
    except _pq.PqError:
        return "the hidden step part is not values the leaf takes"
    if d_new != q["s"][8:16]:
        return "the step's d_new does not rebuild from this body's head, commitments, notes, tags and fee"
    return None

def link(p: "_pq.PqStep", old: dict, st: list, acct: list, beacon: list, prev_body=None) -> "str | None":

    if not (isinstance(st, list) and len(st) == 17):
        return "a malformed statement"
    if prev_body is not None:
        q = prev_body.get("pq") if isinstance(prev_body, dict) else None
        if prev_body.get("new_head") == old and shape_ok(q):
            if list(q["s"][8:16]) != list(st[:8]):
                return "the step proof does not start at the head its predecessor certified"
            return None
    if old.get("genesis") is True and old.get("index") == 0:
        e = old.get("epoch")
        if type(e) is not int or not 0 <= e < P_KB:
            return "a seed head epoch outside the field"
        if p.opendigest(list(acct) + list(beacon) + [0, e, 0, 0]) != list(st[:8]):
            return "the first step proof does not start at the seed head"
        return None
    return "a hidden head not reached from the opening or a proven predecessor"
