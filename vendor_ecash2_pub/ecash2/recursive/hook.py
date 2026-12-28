import hashlib
import os
import secrets
import threading

from . import pq as _pq

P_KB = _pq.P_KB
CAP = _pq.BANKNOTE_CAP

WIDE_CAP = (1 << 63) - 1

def cap(P) -> int:
    return WIDE_CAP if getattr(P, "recursive_proof", False) else CAP
INDEX_LIMIT = 1 << 24
ZERO8 = [0] * 8
PROOFS: dict = {}
STATS = {"stated": 0, "proved": 0, "checked": 0, "refused": 0, "out_of_scope": 0, "prove_s": [], "check_s": [], "check_held_s": [],
         "open_s": []}
_lock = threading.Lock()
_procs: dict = {}

CHECKER_PROCS = max(1, int(os.environ.get("ECASH2_CHECKER_PROCS", "1") or 1))
_turn = 0
_KEYS: dict = {}
_ACCT: dict = {}
SPENT_TAGS: dict = {}
PENDING: dict = {}

def key8(name) -> list:
    with _lock:
        if name not in _KEYS:
            _KEYS[name] = blind8()
        return _KEYS[name]

def acct8(name) -> list:

    if name not in _ACCT:
        p = proc("checker")
        _ACCT[name] = p.accountkc(fe8("acct", name), p.keyc(key8(name)))
    return _ACCT[name]

def suite(P) -> str:

    return "b3" if getattr(P, "pq_merkle_blake3", False) else "p2"

def proc(role: str, c: int = CAP, s: str = "p2") -> "_pq.PqStep":

    with _lock:
        k = role if c == CAP else (role, c)
        if s != "p2":
            k = (k, s)
        if role == "checker" and CHECKER_PROCS > 1:
            ps = _procs.get(("pool", k))
            if ps is None:
                ps = _procs[("pool", k)] = [None] * CHECKER_PROCS
            for i, q in enumerate(ps):
                if q is None or q.p.poll() is not None:
                    ps[i] = _pq.PqStep(c, suite=s)
            return pick(ps)
        p = _procs.get(k)
        if p is None or p.p.poll() is not None:
            p = _procs[k] = _pq.PqStep(c, suite=s)
        return p

def pick(ps: list):

    global _turn
    for q in ps:
        if not q.lock.locked():
            return q
    _turn = (_turn + 1) % len(ps)
    return ps[_turn]

def tier_spec_for(P) -> str:

    from .. import core, hidden
    prof = hidden.PROFILES[P.profile]
    bands = list(prof.bands) if prof.bands else [(1, prof.cap)]
    num, den = P.hidden_toll_rate
    tr = core.toll_rule(P, core.USD_RATE)
    if tr is not None:
        floor, num, den, bits = tr
    else:
        floor, num, bits = core.fee_for(P, [], core.USD_RATE, form=True), 0, P.hidden_toll_bits
    return _pq.tier_spec(bands, floor, num, den, bits)

def close_all():
    with _lock:
        for p in _procs.values():
            for q in (p if isinstance(p, list) else [p]):
                try:
                    q.close()
                except Exception:
                    pass
        _procs.clear()

def fe8(*parts) -> list:

    h = hashlib.sha256("|".join(map(str, parts)).encode()).digest()
    return [int.from_bytes(h[4 * i:4 * i + 4], "big") % P_KB for i in range(8)]

def blind8() -> list:
    return [secrets.randbelow(P_KB) for _ in range(8)]

def scope_why(P, body: dict) -> "str | None":

    old, new = body.get("old_head", {}), body.get("new_head", {})
    if "balance" not in old or "balance" not in new:
        return "hidden amounts (the leaf takes open amounts as built)"
    opening = old.get("genesis") is True and old.get("index") == 0
    outs, folds = body.get("outputs", []), body.get("folds", [])
    if len(outs) > 1:
        return "two or more outputs"
    if len(folds) > 2:
        return "more than two folds"
    if outs:
        a = outs[0].get("amount")
        if type(a) is not int or not (0 < a <= cap(P)):
            return "an output outside (0, banknote cap]" if cap(P) == CAP else "an output outside (0, 2**63)"
    if not opening and new.get("fee_credit", 0) > old.get("fee_credit", 0):
        return "a fee credit that rises"
    i = old.get("index")
    if type(i) is not int or not (0 <= i < INDEX_LIMIT):
        return "an old head's index at or past 2**24 (the leaf's index check, COUNT_BITS; tester R6)"
    for v in (old["balance"], new["balance"], old["fee_credit"], new["fee_credit"], body.get("fee", 0),
              *[d.get("amount", 0) for d in folds]):
        if type(v) is not int or not (0 <= v < 1 << 63):
            return "an amount outside [0, 2**63)"
    return None

def _v8(x) -> bool:
    return isinstance(x, list) and len(x) == 8 and all(type(y) is int and 0 <= y < P_KB for y in x)

def _pq_shape_ok(s) -> bool:

    if not (isinstance(s, dict) and set(s) - {"c", "ce", "x"} == {"s", "r", "t"} and isinstance(s["t"], list) and len(s["t"]) == 2
            and all(_v8(x) for x in s["t"]) and isinstance(s["s"], list) and len(s["s"]) == 17
            and all(type(x) is int and 0 <= x < P_KB for x in s["s"]) and s["s"][16] == 1):
        return False
    r = s["r"]
    return (isinstance(r, dict) and set(r) == {"bal", "fc", "out", "folds"} and _v8(r["bal"]) and _v8(r["fc"])
            and _v8(r["out"]) and isinstance(r["folds"], list) and len(r["folds"]) == 2 and all(_v8(f) for f in r["folds"]))

def _out(body: dict) -> tuple:

    outs = body.get("outputs", [])
    return (acct8(outs[0]["payee"]), outs[0]["amount"]) if outs else (ZERO8, 0)

def _key(body: dict) -> bytes:
    from ..core import H, canon
    b = {k: v for k, v in body.items() if k not in ("pq", "zk")}
    return H("pqkey", canon(b))

def credit_r_out(fold) -> "list | None":

    if not isinstance(fold, dict) or fold.get("kind") != "credit" or fold.get("out") != 0:
        return None
    c = fold.get("cert_obj")
    q = getattr(c, "body", {}).get("pq") if c is not None else None
    if not _pq_shape_ok(q):
        return None
    return list(q["r"]["out"])

def attach(wallet, body: dict, fold_objs=()) -> None:

    if getattr(wallet.P, "account_level", False):
        from . import level
        level.payer_check(wallet, body.get("outputs"))
    if scope_why(wallet.P, body) is not None:
        STATS["out_of_scope"] += 1
        if getattr(wallet.P, "account_level", False):
            from . import level
            level.scope_guard(wallet, scope_why(wallet.P, body))
        if getattr(wallet.P, "recursive_proof", False):
            from . import chainhook
            chainhook.outside(wallet)
        return
    if _classical(wallet):
        return
    pend = wallet.__dict__.setdefault("_pq_pend", {})
    k = _key(body)
    if k not in pend:
        old, new = body["old_head"], body["new_head"]
        st = getattr(wallet, "_pq_state", None)
        if st is None or st["index"] != old["index"]:
            st = {"index": old["index"], "r_bal": ZERO8, "r_fc": ZERO8, "pay": ZERO8}
        folds = list(body["folds"]) + [{"amount": 0}] * (2 - len(body["folds"]))
        out = _out(body)
        r_bal, r_fc, r_out = blind8(), blind8(), blind8()
        fr = [blind8(), blind8()]
        for i, f in enumerate(list(fold_objs)[:2]):
            ro = credit_r_out(f)
            if ro is not None:
                fr[i] = ro
        nums = (fe8("acct", old["account"]) + key8(old["account"]) + fe8("beacon", old["beacon"])
                + [old["index"], old["epoch"], old["balance"]] + st["r_bal"] + [old["fee_credit"]] + st["r_fc"]
                + st["pay"] + [new["epoch"], new["balance"]] + r_bal + [new["fee_credit"]] + r_fc + [body["fee"]]
                + out[0] + [out[1]] + r_out
                + [folds[0]["amount"]] + fr[0] + [folds[1]["amount"]] + fr[1])
        stmt, pay, _parts = proc("payer", cap(wallet.P)).statement(nums)
        tags = _parts["tags"]
        STATS["stated"] += 1
        pend[k] = {"nums": nums, "pq": {"s": stmt, "r": {"bal": r_bal, "fc": r_fc, "out": r_out, "folds": fr},
                                        "t": tags},
                   "next": {"index": new["index"], "r_bal": r_bal, "r_fc": r_fc, "pay": pay}}
        if len(pend) > 64:
            pend.pop(next(iter(pend)))
    q = pend[k]["pq"]
    if getattr(wallet.P, "recursive_proof", False) and "c" not in pend[k]:
        from . import chainhook
        body["pq"] = {"s": q["s"]}
        chainhook.claim(wallet, body)
        pend[k]["c"] = body["pq"]["c"]
        if "ce" in body["pq"]:
            pend[k]["ce"] = body["pq"]["ce"]
        if "x" in body["pq"]:
            pend[k]["x"] = body["pq"]["x"]
    body["pq"] = {"s": list(q["s"]), "r": {"bal": list(q["r"]["bal"]), "fc": list(q["r"]["fc"]),
                                            "out": list(q["r"]["out"]), "folds": [list(f) for f in q["r"]["folds"]]},
                  "t": [list(x) for x in q["t"]]}
    if "c" in pend[k]:
        body["pq"]["c"] = pend[k]["c"]
    if "ce" in pend[k]:
        body["pq"]["ce"] = pend[k]["ce"]
    if "x" in pend[k]:
        body["pq"]["x"] = pend[k]["x"]

def _classical(wallet) -> bool:

    return bool(getattr(wallet.P, "account_level", False)) and getattr(wallet, "level_choice", None) == 0

def _classical_body(P, cert) -> bool:

    if not getattr(P, "account_level", False):
        return False
    from . import level
    return level.is_opening(cert.body) or level.account_rank(P, cert) == level.CLASSICAL

def start(wallet, req) -> None:

    body = req.body
    if "pq" not in body:
        return
    ent = wallet.__dict__.get("_pq_pend", {}).get(_key(body))
    if ent is None or "fut" in ent:
        return
    import time
    ent["t0"] = time.monotonic()
    ent["fut"] = proc("payer", ent.get("cap", cap(wallet.P)), suite(wallet.P)).prove_async(ent["nums"])
    wallet.__dict__.setdefault("_pq_live", {})[req.digest()] = ent

def join(wallet, cert) -> None:

    import time
    ent = wallet.__dict__.get("_pq_live", {}).pop(cert.digest(), None)
    if ent is None:
        return
    st, proof = ent["fut"].result(timeout=120)
    STATS["prove_s"].append(time.monotonic() - ent["t0"])
    if list(st) != list(cert.body["pq"]["s"]):
        raise RuntimeError("pqstep proved another statement")
    PROOFS[cert.digest()] = proof
    STATS["proved"] += 1
    wallet._pq_state = dict(ent["next"])
    if getattr(wallet.P, "recursive_proof", False):
        from . import chainhook
        chainhook.step(wallet, cert, ent["nums"])
    wallet.__dict__.get("_pq_pend", {}).pop(_key(cert.body), None)

def _pub(body: dict) -> list:

    s = body["pq"]
    new, r = body["new_head"], s["r"]
    out = _out(body)
    folds = list(body["folds"]) + [{"amount": 0}] * (2 - len(body["folds"]))
    return (acct8(new["account"]) + fe8("beacon", new["beacon"]) + [new["index"], new["epoch"], new["balance"]]
            + r["bal"] + [new["fee_credit"]] + r["fc"] + [body["fee"]] + out[0] + [out[1]]
            + r["out"] + [folds[0]["amount"]] + r["folds"][0] + [folds[1]["amount"]] + r["folds"][1]
            + s["t"][0] + s["t"][1])

def check(P, cert) -> "str | None":

    import time
    body = cert.body
    if getattr(P, "account_level", False):
        from . import level
        why = level.check(P, cert)
        if why:
            return why
    if is_hidden(body) and getattr(P, "pq_hidden_form", False):
        return check_hidden(P, cert)
    s = body.get("pq")
    why = scope_why(P, body)
    if s is None:
        if why is None and _classical_body(P, cert):
            return None
        return None if why is not None else "no step proof for a payment the leaf covers (pq_step_proof)"
    if why is not None:
        return f"a step proof on a payment outside the leaf: {why}"
    if not _pq_shape_ok(s):
        return "a malformed step statement"
    if ("c" in s) != bool(getattr(P, "recursive_proof", False)):
        return "a chain claim where the rules have none, or none where they need one (recursive_proof)"
    st = s["s"]
    prev = getattr(cert, "prev", None)
    old = body["old_head"]
    linked = prev is not None and prev.body.get("new_head") == old and _pq_shape_ok(prev.body.get("pq"))
    if linked:
        if list(prev.body["pq"]["s"][8:16]) != list(st[:8]):
            return "the step proof does not start at the head its predecessor certified"
    else:
        t_o = time.monotonic()
        anchor = proc("checker").opendigest(acct8(old["account"]) + fe8("beacon", old["beacon"])
                                            + [old["index"], old["epoch"], old["balance"], old["fee_credit"]])
        STATS["open_s"].append(time.monotonic() - t_o)
        if anchor != list(st[:8]):
            return "the first step proof does not start at the certified old head"
    for i, f in enumerate(list(getattr(cert, "folds", None) or [])[:2]):
        ro = credit_r_out(f)
        if ro is not None and list(s["r"]["folds"][i]) != ro:
            return "a fold note is not the credited payment's output note (D7)"
    try:
        t_o = time.monotonic()
        d_new = proc("checker").opennew(_pub(body))
        STATS["open_s"].append(time.monotonic() - t_o)
    except _pq.PqError:
        return "the body's new head and payment are not open values the leaf takes"
    if d_new != list(st[8:16]):
        return ("the step's d_new does not open to this body's new head and payment (account, index, epoch, balance, "
                "fee credit, fee, output, folds)")
    proof = PROOFS.get(cert.digest())
    if proof is None:
        return "no step proof with the acceptance request"
    t = time.monotonic()
    cp = proc("checker", cap(P), suite(P))
    ok = cp.check(st, proof)
    STATS["check_s"].append(time.monotonic() - t)
    STATS["check_held_s"].append(getattr(cp.held, "s", 0.0))
    STATS["checked"] += 1
    if not ok:
        STATS["refused"] += 1
        return "the step proof does not check"
    if getattr(P, "recursive_proof", False):
        from . import chainhook
        why = chainhook.check(P, cert)
        if why:
            return why

    ho = tuple(st[:8])
    named = [tuple(s["t"][i]) for i in range(min(2, len(body["folds"])))]

    free = set()
    hp, went_on = None, set()
    if linked:
        pp = prev.body["pq"]
        try:
            prev_open = proc("checker").opennew(_pub(prev.body)) == list(st[:8])
        except (_pq.PqError, KeyError, IndexError, TypeError):
            prev_open = False
        if prev_open:
            hp = tuple(pp["s"][:8])
            went_on = {tuple(pp["t"][i]) for i in range(min(2, len(prev.body.get("folds", []))))}
    with _lock:
        if hp is not None:
            free = {x for x, k in SPENT_TAGS.items() if k == hp and x not in went_on}
        if any(SPENT_TAGS.get(x, ho) != ho and x not in free for x in named):
            return "a fold tag already spent by another payment (D7: one credit folded twice)"
        for x in named:
            if x not in free:
                SPENT_TAGS[x] = ho
        PENDING[cert.digest()] = (hp, frozenset(went_on), ho, tuple(named))
    return None

def commit(P, cert) -> None:

    if getattr(P, "account_level", False):
        from . import level
        level.commit(P, cert)
    if getattr(P, "recursive_proof", False):
        from . import chainhook
        chainhook.commit(P, cert)
    with _lock:
        ent = PENDING.pop(cert.digest(), None)
        if ent is None:
            return
        hp, went_on, ho, named = ent
        if hp is not None:
            for x in [x for x, k in SPENT_TAGS.items() if k == hp and x not in went_on]:
                del SPENT_TAGS[x]
        for x in named:
            if SPENT_TAGS.get(x, ho) == ho:
                SPENT_TAGS[x] = ho

SEALED_R: dict = {}

def is_hidden(body: dict) -> bool:
    return "balance_c" in body.get("old_head", {})

def _hq(cert) -> "dict | None":

    from . import hiddenform
    q = getattr(cert, "body", {}).get("pq") if cert is not None else None
    return q if hiddenform.shape_ok(q) else None

def _fold_kind(P, f) -> tuple:

    from .. import core
    if not isinstance(f, dict):
        return ("none", "a fold the leaf cannot read")
    d = core.fold_descriptor(f, P)
    if "amount" in d:
        return ("open", d["amount"])
    c = f.get("cert_obj")
    if f.get("out") != 0 or _hq(c) is None:
        return ("none", "a hidden credit from a payment without the hidden step part")
    return ("hidden", c)

def hidden_scope_why(P, body: dict, prev=None, folds=()) -> "str | None":

    old, new = body.get("old_head", {}), body.get("new_head", {})
    if not ("balance_c" in old and "balance_c" in new):
        return "not a hidden body"
    outs, fl = body.get("outputs", []), list(folds or [])
    if len(outs) > 1:
        return "two or more outputs"
    if len(body.get("folds", [])) > 2 or len(fl) != len(body.get("folds", [])):
        return "more than two folds"
    band = body.get("band")
    if outs and not (isinstance(band, list) and len(band) == 2 and type(band[1]) is int and 0 < band[1] <= WIDE_CAP):
        return "an output whose band reaches past the leaf's cap"
    i = old.get("index")
    if type(i) is not int or not (0 <= i < INDEX_LIMIT):
        return "an old head's index at or past 2**24"
    if type(body.get("fee")) is not int or not 0 <= body["fee"] < 1 << 63:
        return "a fee outside [0, 2**63)"
    seed = old.get("genesis") is True and i == 0
    pb = getattr(prev, "body", None) if prev is not None else None
    if not seed and not (isinstance(pb, dict) and pb.get("new_head") == old and _hq(prev) is not None):
        return "a hidden head not reached from the opening or a proven predecessor"
    for f in fl:
        k = _fold_kind(P, f)
        if k[0] == "none":
            return k[1]
    return None

def attach_hidden(wallet, body: dict, folds, outputs, nbv: int, nfv: int) -> None:

    from .. import core
    from . import hiddenform
    P = wallet.P
    if getattr(P, "account_level", False):
        from . import level
        level.payer_check(wallet, outputs)
    hw = hidden_scope_why(P, body, wallet.last, folds)
    if hw is not None:
        STATS["out_of_scope"] += 1
        if getattr(P, "account_level", False):
            from . import level
            level.scope_guard(wallet, hw)
        if getattr(P, "recursive_proof", False):
            from . import chainhook
            chainhook.outside(wallet)
        return
    if _classical(wallet):
        return
    old, new = body["old_head"], body["new_head"]
    seed = old.get("genesis") is True and old.get("index") == 0
    if not seed and nfv > wallet.fc_open.v:
        raise core.Refused("pq_hidden_form: the fee credit rises only at the opening (the leaf's rule)")
    st = getattr(wallet, "_pq_state", None)
    if seed or st is None or st["index"] != old["index"]:
        if not seed:
            raise core.Refused("pq_hidden_form: the wallet lost its hidden step state")
        st = {"index": 0, "r_bal": ZERO8, "r_fc": ZERO8, "pay": ZERO8}
    old_bal, old_fc = (0, 0) if seed else (wallet.bal_open.v, wallet.fc_open.v)
    slots, open_slots = [], []
    for i, f in enumerate(folds):
        k = _fold_kind(P, f)
        if k[0] == "open":
            slots.append((k[1], blind8()))
            open_slots.append(i)
        else:
            op = wallet.opening_of(k[1], 0)
            r = SEALED_R.get(tuple(k[1].body["pq"]["h"]["out"]))
            if op is None or r is None:
                raise core.Refused("pq_hidden_form: a credit this owner cannot open to the hash form")
            slots.append((op[0], list(r)))
    m = len(slots)
    slots += [(0, blind8()) for _ in range(2 - m)]
    out = (acct8(outputs[0]["payee"]), outputs[0]["amount"]) if outputs else (ZERO8, 0)
    r_bal, r_fc, r_out = blind8(), blind8(), blind8()
    nums = (fe8("acct", old["account"]) + key8(old["account"]) + fe8("beacon", old["beacon"])
            + [old["index"], old["epoch"], old_bal] + st["r_bal"] + [old_fc] + st["r_fc"]
            + st["pay"] + [new["epoch"], nbv] + r_bal + [nfv] + r_fc + [body["fee"]]
            + out[0] + [out[1]] + r_out
            + [slots[0][0]] + slots[0][1] + [slots[1][0]] + slots[1][1])
    p = proc("payer", WIDE_CAP)
    q = hiddenform.build(p, nums, m, open_slots=tuple(open_slots))
    _stmt, pay, _parts = p.statement(nums)
    STATS["stated"] += 1
    if outputs:
        SEALED_R[tuple(q["h"]["out"])] = r_out
    body["pq"] = q
    if getattr(P, "recursive_proof", False):
        from . import chainhook
        chainhook.claim(wallet, body)
    pend = wallet.__dict__.setdefault("_pq_pend", {})
    pend[_key(body)] = {"nums": nums, "pq": q, "cap": WIDE_CAP, "next": {"index": new["index"], "r_bal": r_bal, "r_fc": r_fc, "pay": pay}}
    if len(pend) > 64:
        pend.pop(next(iter(pend)))

def check_hidden(P, cert) -> "str | None":

    import time
    from . import hiddenform
    body = cert.body
    q = body.get("pq")
    prev = getattr(cert, "prev", None)
    folds = list(getattr(cert, "folds", None) or [])
    why = hidden_scope_why(P, body, prev, folds)
    if q is None:
        if why is None and _classical_body(P, cert):
            return None
        return None if why is not None else "no hidden step part for a payment the hidden form covers (pq_hidden_form)"
    if why is not None:
        return f"a hidden step part on a payment outside the hidden form: {why}"
    if not hiddenform.shape_ok(q):
        return "a malformed hidden step part"
    if ("c" in q) != bool(getattr(P, "recursive_proof", False)):
        return "a chain claim where the rules have none, or none where they need one (recursive_proof)"
    old, new = body["old_head"], body["new_head"]
    pc = proc("checker")
    pb = prev.body if prev is not None and prev.body.get("new_head") == old else None
    why = hiddenform.link(pc, old, q["s"], acct8(old["account"]), fe8("beacon", old["beacon"]), pb)
    if why:
        return why
    credit = []
    for f in folds:
        k = _fold_kind(P, f)
        credit.append((hiddenform.OPEN, k[1]) if k[0] == "open" else list(k[1].body["pq"]["h"]["out"]))
    if new.get("account") != old.get("account") or new.get("beacon") != old.get("beacon") \
            or new.get("index") != old.get("index", -2) + 1:
        return "a hidden new head that does not follow its old head"
    t_o = time.monotonic()
    why = hiddenform.check(pc, acct8(new["account"]), fe8("beacon", new["beacon"]), new["index"], new["epoch"],
                           body["fee"], q, len(folds), credit)
    STATS["open_s"].append(time.monotonic() - t_o)
    if why:
        return why
    proof = PROOFS.get(cert.digest())
    if proof is None:
        return "no step proof with the acceptance request"
    t = time.monotonic()
    cp = proc("checker", WIDE_CAP, suite(P))
    ok = cp.check(q["s"], proof)
    STATS["check_s"].append(time.monotonic() - t)
    STATS["check_held_s"].append(getattr(cp.held, "s", 0.0))
    STATS["checked"] += 1
    if not ok:
        STATS["refused"] += 1
        return "the step proof does not check"
    if getattr(P, "recursive_proof", False):
        from . import chainhook
        why = chainhook.check(P, cert)
        if why:
            return why

    ho = tuple(q["s"][:8])
    named = [tuple(q["h"]["tags"][i]) for i in range(q["m"])]
    hp, went_on = None, set()
    pq_prev = _hq(prev) if pb is not None else None
    if pq_prev is not None:
        hp = tuple(pq_prev["s"][:8])
        went_on = {tuple(pq_prev["h"]["tags"][i]) for i in range(pq_prev["m"])}
    with _lock:
        free = {x for x, k in SPENT_TAGS.items() if k == hp and x not in went_on} if hp is not None else set()
        if any(SPENT_TAGS.get(x, ho) != ho and x not in free for x in named):
            return "a fold tag already spent by another payment (D7: one credit folded twice)"
        for x in named:
            if x not in free:
                SPENT_TAGS[x] = ho
        PENDING[cert.digest()] = (hp, frozenset(went_on), ho, tuple(named))
    return None
