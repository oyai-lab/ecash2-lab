import json
import os
import statistics
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2 import core
from ecash2.core import Lab, Refused, default_params
from ecash2.recursive import hook

SEATS = int(os.environ.get("LAB_SEATS", "400"))

B3 = os.environ.get("PQ_B3") == "1"
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name)

def lab(on):
    P = default_params(pq_step_proof=on, pq_merkle_blake3=on and B3)
    L = Lab(P, seats=SEATS, seed=7, stake=10**12)
    a, b = L.open_account("a", 50_000_000), L.open_account("b", 0)
    return P, L, a, b

def a_checker(L, cert):
    vps = core.verifier_places(L.P, L.roster, cert.spent_head()) if hasattr(L, "P") else None
    return vps

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6

    P, L, a, b = lab(False)
    c = a.pay([{"payee": b.account, "amount": 1000}])
    t("off: no statement in the body", "pq" not in c.body)
    t("off: the hook never ran", hook.STATS["stated"] == 0 and hook.STATS["checked"] == 0)

    P, L, a, b = lab(True)
    pr0 = hook.STATS["proved"]
    c1 = a.pay([{"payee": b.account, "amount": 1000}])
    t("on: the body carries a 17-value statement", hook._pq_shape_ok(c1.body.get("pq")))

    import copy as _copy
    deep = _copy.deepcopy(c1.body)
    deep["old_head"]["index"] = (1 << 24) - 1
    t("R6: index 2**24 - 1 is still in scope", hook.scope_why(P, deep) is None)
    deep["old_head"]["index"] = 1 << 24
    t("R6: index 2**24 is outside scope (no statement asked; the payment goes on without one)",
      hook.scope_why(P, deep) is not None)
    t("on: proved and accepted", hook.STATS["proved"] == pr0 + 1 and getattr(a, "accept_error", None) is None
      and hook.STATS["checked"] >= P.u and hook.STATS["refused"] == 0)
    c2 = a.pay([{"payee": b.account, "amount": 1001}])

    op = c1.prev
    g = op.body["old_head"] if op is not None else {}
    seed_d = hook.proc("checker").opendigest(hook.acct8(g.get("account")) + hook.fe8("beacon", g.get("beacon"))
                                             + [0, g.get("epoch", 0), 0, 0]) if op is not None else None
    t("opening: covered, its statement starts at the seed head's digest", op is not None and g.get("genesis") is True
      and hook._pq_shape_ok(op.body.get("pq")) and op.body["pq"]["s"][:8] == seed_d and op.body["outputs"] == [])
    t("opening: the first payment starts at the opening's d_new (back to the seed)",
      op is not None and c1.body["pq"]["s"][:8] == op.body["pq"]["s"][8:16])
    t("opening: the checker passes it", op is not None and hook.check(P, op) is None)
    if op is not None:
        import copy as _c
        ob = _c.deepcopy(op)
        ob.body["new_head"]["fee_credit"] += 1
        hook.PROOFS[ob.digest()] = hook.PROOFS[op.digest()]
        t("opening: refused, its fee credit raised by one", hook.check(P, ob) is not None)
    t("on: the next payment starts where the last ended (d_old = previous d_new)",
      c2.body["pq"]["s"][:8] == c1.body["pq"]["s"][8:16] and getattr(a, "accept_error", None) is None)
    t("on: the predecessor carried with the certificate", c2.prev is not None and "pq" in c2.prev.body)
    t("payer and checker processes pin one verifier artifact",
      hook.proc("payer").verifier() == hook.proc("checker").verifier())

    def refused(cert):
        return hook.check(P, cert) is not None
    t("checker passes the honest payment", hook.check(P, c2) is None)
    good = hook.PROOFS[c2.digest()]
    hook.PROOFS.pop(c2.digest())
    t("refused: no proof with the request", refused(c2))
    bad = bytearray(good)
    bad[len(bad) // 3] ^= 1
    hook.PROOFS[c2.digest()] = bytes(bad)
    t("refused: one flipped byte", refused(c2))
    hook.PROOFS[c2.digest()] = hook.PROOFS[c1.digest()]
    t("refused: the proof of another payment", refused(c2))
    hook.PROOFS[c2.digest()] = good
    import copy
    c3 = copy.deepcopy(c2)
    c3.prev.body["pq"]["s"][8] = (c3.prev.body["pq"]["s"][8] + 1) % hook.P_KB
    t("refused: d_old not the predecessor's certified d_new", refused(c3))
    c9 = copy.deepcopy(c1)
    t("first step after the opening checks against the certified old head", hook.check(P, c1) is None)
    c9.body["old_head"] = dict(c9.body["old_head"])
    c9.body["old_head"]["balance"] += 1
    hook.PROOFS[c9.digest()] = hook.PROOFS[c1.digest()]
    t("refused: first step whose d_old is not the certified old head", refused(c9))
    c4 = copy.deepcopy(c2)
    del c4.body["pq"]
    t("refused: a covered payment with no statement", refused(c4))
    c5 = copy.deepcopy(c2)
    c5.body["outputs"] = c5.body["outputs"] * 2
    t("refused: a statement on a payment outside the leaf", refused(c5))
    c6 = copy.deepcopy(c2)
    c6.body["pq"]["s"][16] = 2
    hook.PROOFS[c6.digest()] = good
    t("refused: a malformed statement (count 2)", refused(c6))
    for name, edit in (("index", lambda b: b["new_head"].__setitem__("index", b["new_head"]["index"] + 1)),
                       ("epoch", lambda b: b["new_head"].__setitem__("epoch", b["new_head"]["epoch"] + 1)),
                       ("fee", lambda b: b.__setitem__("fee", b["fee"] + 1)),
                       ("output blinder", lambda b: b["pq"]["r"]["out"].__setitem__(0, (b["pq"]["r"]["out"][0] + 1) % hook.P_KB)),

                       ("output amount", lambda b: b["outputs"][0].__setitem__("amount", b["outputs"][0]["amount"] + 1)),
                       ("output payee", lambda b: b["outputs"][0].__setitem__("payee", "someone else")),
                       ("new balance", lambda b: b["new_head"].__setitem__("balance", b["new_head"]["balance"] + 1)),
                       ("new fee credit", lambda b: b["new_head"].__setitem__("fee_credit", b["new_head"]["fee_credit"] - 1)),
                       ("a fold the proof does not carry", lambda b: b["folds"].append({"kind": "credit", "nul": "00", "amount": 5}))):
        c8 = copy.deepcopy(c2)
        edit(c8.body)
        hook.PROOFS[c8.digest()] = good
        why = hook.check(P, c8)
        t(f"refused: d_new does not open to the body ({name} changed)", why is not None and ("d_new" in why or "open values" in why))

    L_ = L
    b.pay([{"payee": a.account, "amount": 500}], [L_.credit(c1, 0)])
    cb = b.pay([{"payee": a.account, "amount": 400}], [L_.credit(c2, 0)])
    t("D7: a covered fold takes the credited payment's output blinder",
      "pq" in cb.body and cb.body["pq"]["r"]["folds"][0] == c2.body["pq"]["r"]["out"]
      and getattr(b, "accept_error", None) is None and hook.check(P, cb) is None)
    cd = copy.deepcopy(cb)
    cd.body["pq"]["r"]["folds"][0] = hook.blind8()
    hook.PROOFS[cd.digest()] = hook.PROOFS[cb.digest()]
    why = hook.check(P, cd)
    t("D7: refused, a fold note that is not the credited payment's output note", why is not None and "D7" in why)

    t("D7: the covered fold's tag is in the body and checks again for the same body", len(cb.body["pq"]["t"]) == 2
      and hook.check(P, cb) is None and tuple(cb.body["pq"]["t"][0]) in hook.SPENT_TAGS)
    ce = copy.deepcopy(cb)
    ce.body["pq"]["t"][0][0] = (ce.body["pq"]["t"][0][0] + 1) % hook.P_KB
    hook.PROOFS[ce.digest()] = hook.PROOFS[cb.digest()]
    why = hook.check(P, ce)
    t("D7: refused, a fold tag that is not the one proved (d_new)", why is not None and "d_new" in why)
    cf = copy.deepcopy(cb)
    del cf.body["pq"]["t"]
    hook.PROOFS[cf.digest()] = hook.PROOFS[cb.digest()]
    t("D7: refused, the fold tags left out of the body", refused(cf))
    tag0 = tuple(cb.body["pq"]["t"][0])
    keep = hook.SPENT_TAGS[tag0]
    hook.SPENT_TAGS[tag0] = b"another payment's body"
    why = hook.check(P, cb)
    hook.SPENT_TAGS[tag0] = keep
    t("D7: refused, a fold tag already spent by another payment (one credit folded twice)",
      why is not None and "already spent" in why)

    x = L.open_account("x", 0)
    cx0 = a.pay([{"payee": x.account, "amount": 900}])
    cx = a.pay([{"payee": x.account, "amount": 700}])
    x.pay([{"payee": a.account, "amount": 100}], [L.credit(cx0, 0)])
    reps = []
    for amt in (300, 299):
        rq = x.build([{"payee": a.account, "amount": amt}], [L.credit(cx, 0)])
        ent = x.__dict__["_pq_pend"][hook._key(rq.body)]
        hook.PROOFS[rq.digest()] = hook.proc("payer", hook.CAP, hook.suite(P)).prove(ent["nums"])[1]
        reps.append(rq)
    w1, w2 = hook.check(P, reps[0]), hook.check(P, reps[1])
    t("R3: two bodies from one old head folding one credit: the first checks", w1 is None and "pq" in reps[0].body)
    t("R3: the replacement body from the same old head checks too (liveness)", w2 is None)
    t("R3: both carry the same fold tag (one credit)", reps[0].body["pq"]["t"][0] == reps[1].body["pq"]["t"][0])
    tg = tuple(reps[1].body["pq"]["t"][0])
    keep = hook.SPENT_TAGS[tg]
    hook.SPENT_TAGS[tg] = tuple(reps[1].body["pq"]["s"][8:16])
    why = hook.check(P, reps[1])
    hook.SPENT_TAGS[tg] = keep
    t("R3: refused, the same tag kept by a step from another old head", why is not None and "already spent" in why)

    x.pay([{"payee": a.account, "amount": 298}])
    t("release: the body that went on names no fold and is accepted", getattr(x, "accept_error", None) is None)
    cr = x.pay([{"payee": a.account, "amount": 297}], [L.credit(cx, 0)])
    t("release: the credit left kept by a body that did not go on is folded at the next step",
      getattr(x, "accept_error", None) is None and "pq" in cr.body)
    rq2 = x.build([{"payee": a.account, "amount": 296}], [L.credit(cx, 0)])
    if "pq" in rq2.body:
        ent2 = x.__dict__["_pq_pend"][hook._key(rq2.body)]
        hook.PROOFS[rq2.digest()] = hook.proc("payer", hook.CAP, hook.suite(P)).prove(ent2["nums"])[1]
        why2 = hook.check(P, rq2)
    else:
        why2 = "not built: the wallet refused the second fold itself"
    t("release: the same credit folded again from the next head is refused (OneFold)", why2 is not None)

    t1, h0 = tuple(cb.body["pq"]["t"][0]), tuple(cb.body["pq"]["s"][:8])
    cb2 = b.pay([{"payee": a.account, "amount": 300}])
    t("D14 guard: b's next payment (from cb's head, no fold) accepted; cb's tag still kept by cb's old head",
      getattr(b, "accept_error", None) is None and "pq" in cb2.body and hook.SPENT_TAGS.get(t1) == h0)
    for name, edit in (("its tag list edited", lambda q: q.body["pq"]["t"].__setitem__(0, hook.blind8())),
                       ("its fold list emptied", lambda q: q.body.__setitem__("folds", []))):
        f = copy.deepcopy(cb2)
        f.prev = copy.deepcopy(cb2.prev)
        edit(f.prev)
        hook.check(P, f)
        t(f"D14: a forged predecessor ({name}) frees no kept tag at check", hook.SPENT_TAGS.get(t1) == h0)
        hook.commit(P, f)
        t(f"D14: ... nor at commit", hook.SPENT_TAGS.get(t1) == h0)
        hook.SPENT_TAGS[t1] = h0
    rq3 = b.build([{"payee": a.account, "amount": 200}], [L.credit(c2, 0)])
    if "pq" in rq3.body:
        ent3 = b.__dict__["_pq_pend"][hook._key(rq3.body)]
        hook.PROOFS[rq3.digest()] = hook.proc("payer", hook.CAP, hook.suite(P)).prove(ent3["nums"])[1]
        why3 = hook.check(P, rq3)
    else:
        why3 = "not built: the wallet refused the second fold itself"
    t("D14: after the forged predecessors, b's second fold of the same credit is still refused (OneFold)",
      why3 is not None)

    before = hook.STATS["refused"]
    c7 = a.pay([{"payee": b.account, "amount": 1002}])
    hook.PROOFS.pop(c7.digest())
    try:
        a.acceptance(c7)
        t("end to end: acceptance without the proof refused", False)
    except (Refused, core.Silent):
        t("end to end: acceptance without the proof refused", True)
    hook.STATS["refused"] = before

    big = L.open_account("big", 3 * 10**9)
    r0 = hook.STATS["refused"]
    try:
        g1 = big.pay([{"payee": b.account, "amount": 1000}])
        e1 = getattr(big, "accept_error", None)
        g2 = big.pay([{"payee": b.account, "amount": 1001}])
        e2 = getattr(big, "accept_error", None)
        ok12 = (e1 is None and e2 is None and "pq" in g1.body and "pq" in g2.body
                and g2.body["pq"]["s"][:8] == g1.body["pq"]["s"][8:16] and hook.STATS["refused"] == r0
                and hook.check(P, g2) is None)
    except Exception as ex:
        ok12, g2 = False, None
        print("D12:", repr(ex)[:200])
    t("D12 liveness: a balance of 3e9 (>= p) proves and is accepted, two steps in a row", ok12)
    if g2 is not None:
        gb = copy.deepcopy(g2)
        gb.body["new_head"]["balance"] += 1
        hook.PROOFS[gb.digest()] = hook.PROOFS[g2.digest()]
        t("D12: refused, the same big-balance step with the new balance raised by one", refused(gb))

    for amt in (280_001, 1_000_000_000):
        try:
            gc = big.pay([{"payee": b.account, "amount": amt}])
            okc = getattr(big, "accept_error", None) is None and "pq" in gc.body and hook.check(P, gc) is None
        except Exception as ex:
            okc = False
            print("s41:", repr(ex)[:200])
        t(f"s41: an open payment of {amt} micro-dollars is inside the leaf, proved and accepted", okc)
    t("s41: hook.CAP is $2,800 in micro-dollars", hook.CAP == 2_800_000_000 and hook.cap(P) == 2_800_000_000)
    if g2 is not None:
        e0, e1 = copy.deepcopy(g2.body), copy.deepcopy(g2.body)
        e0["outputs"][0]["amount"] = 2_800_000_000
        e1["outputs"][0]["amount"] = 2_800_000_001
        t("s41: the leaf's scope takes an output of $2,800 and not one micro-dollar more",
          hook.scope_why(P, e0) is None and hook.scope_why(P, e1) is not None)

    times = {}
    for on in (False, True):
        P2, L2, a2, b2 = lab(on)
        a2.pay([{"payee": b2.account, "amount": 999}])
        hook.STATS["prove_s"].clear()
        hook.STATS["check_s"].clear()
        ts = []
        for i in range(n):
            t0 = time.monotonic()
            a2.pay([{"payee": b2.account, "amount": 1000 + i}])
            ts.append(time.monotonic() - t0)
            assert getattr(a2, "accept_error", None) is None, a2.accept_error
        times["on" if on else "off"] = ts
    med = {k: statistics.median(v) for k, v in times.items()}
    out = {"seats": SEATS, "payments": n, "pay_off_s": round(med["off"], 3), "pay_on_s": round(med["on"], 3),
           "ratio": round(med["on"] / med["off"], 3),
           "prove_in_path_ms": round(statistics.median(hook.STATS["prove_s"]) * 1e3, 1),
           "check_ms": round(statistics.median(hook.STATS["check_s"]) * 1e3, 1),
           "checks_per_payment": round(len(hook.STATS["check_s"]) / n, 1),
           "proof_bytes": len(good),
           "basis": "MEASURED, one-process lab, 2 cores, no network, default_params(pq_step_proof=...), medians; "
                    "every checker's check runs in this one process, one after another"}
    print(json.dumps(out))
    hook.close_all()
    print(f"test_hook: {ok} of {ok + len(fails)} passed" + (f"; FAILED {fails}" if fails else ""))
    return out

if __name__ == "__main__":
    main()
