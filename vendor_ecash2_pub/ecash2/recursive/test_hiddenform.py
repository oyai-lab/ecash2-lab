import copy
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from ecash2.recursive import hiddenform as hf
from ecash2.recursive.pq import P_KB, PqError, PqStep
from ecash2.recursive.test_pq import payment, v8

ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name)

def with_folds(a0, a1, amount=1000):

    nums = payment(amount=amount)
    nums[-18], nums[-9] = a0, a1
    nums[53] = 50_000 + a0 + a1 - amount - 2
    return nums

def main():
    s = PqStep()
    try:
        acct = s.accountkc(v8(7), s.keyc(v8(8)))
        other = s.accountkc(v8(70), s.keyc(v8(8)))
        beacon, index, epoch, fee = v8(9), 6, 3, 3
        hd = (acct, beacon, index, epoch, fee)

        def chk(q, n, acct_=acct, fee_=fee, index_=index, epoch_=epoch, credit="own"):
            if credit == "own":
                credit = [list(x) for x in q["h"]["folds"]] if hf.shape_ok(q) else []
            return hf.check(s, acct_, beacon, index_, epoch_, fee_, q, n, credit)

        q1 = hf.build(s, payment(), 1)
        t("m = 1: the hidden part passes", chk(q1, 1) is None)
        q0 = hf.build(s, with_folds(0, 0), 0)
        t("m = 0: the hidden part passes", chk(q0, 0) is None)
        q2 = hf.build(s, with_folds(250, 400), 2)
        t("m = 2: the hidden part passes", chk(q2, 2) is None)
        st, proof = s.prove(payment())
        t("the proof checks against the hidden part's statement", st == q1["s"] and s.check(q1["s"], proof))
        t("the proof does not check against another payment's statement", not s.check(q2["s"], proof))

        bad = copy.deepcopy(q0)
        bad["m"] = 3
        t("m above 2 is refused", chk(bad, 3) is not None)
        bad["m"] = True
        bad["e"] = bad["e"][:1]
        t("m not an int (True) is refused", chk(bad, 1) is not None)
        t("m not the number of folds the body names is refused", chk(q1, 0) is not None and chk(q1, 2) is not None)
        t("an empty slot opened under another account is refused",
          chk(q1, 1, acct_=other) == "an empty fold slot does not open to zero under this body's account")
        money = copy.deepcopy(q1)
        money["m"], money["e"] = 0, [list(payment()[-17:-9])] + q1["e"]
        t("a slot with money passed off as empty is refused", chk(money, 0) is not None)
        try:
            hf.build(s, payment(), 0)
            t("the payer side will not open a slot with money as empty", False)
        except PqError:
            t("the payer side will not open a slot with money as empty", True)
        t("a changed fee is refused", chk(q1, 1, fee_=fee + 1) is not None)
        t("a changed index is refused", chk(q1, 1, index_=index + 1) is not None)
        t("a changed epoch is refused", chk(q1, 1, epoch_=epoch + 1) is not None)
        for k, j in (("bal_c", None), ("fc_c", None), ("out", None), ("folds", 0), ("tags", 0), ("tags", 1)):
            b = copy.deepcopy(q2)
            x = b["h"][k] if j is None else b["h"][k][j]
            x[3] = (x[3] + 1) % P_KB
            t(f"a changed {k}{'' if j is None else ' ' + str(j)} is refused", chk(b, 2) is not None)
        sw = copy.deepcopy(q2)
        sw["h"]["folds"].reverse()
        t("swapped fold notes are refused", chk(sw, 2) is not None)
        sw = copy.deepcopy(q2)
        sw["h"]["bal_c"], sw["h"]["fc_c"] = sw["h"]["fc_c"], sw["h"]["bal_c"]
        t("swapped commitments are refused", chk(sw, 2) is not None)

        qw = hf.build(s, with_folds(250, 0), 1, open_slots=(0,))
        W = [(hf.OPEN, 250)]
        t("open fold: a wire slot opened with its amount passes", chk(qw, 1, credit=W) is None)
        t("open fold: refused, another amount", chk(qw, 1, credit=[(hf.OPEN, 251)]) is not None)
        t("open fold: refused, amount 0", chk(qw, 1, credit=[(hf.OPEN, 0)]) is not None)
        t("open fold: refused, under another account", chk(qw, 1, acct_=other, credit=W) is not None)
        t("open fold: refused, taken as a hidden credit with its own note", chk(qw, 1, credit=[qw["h"]["folds"][0]]) is not None)
        t("open fold: refused, an open credit without its opened blinder", chk(q1, 1, credit=[(hf.OPEN, 250)]) is not None)
        bw = copy.deepcopy(qw)
        bw["o"][0] = [123457] * 8
        t("open fold: refused, another blinder opened", chk(bw, 1, credit=W) is not None)
        bw = copy.deepcopy(qw)
        bw["o"] = [None, None]
        t("open fold: refused, an 'o' not m long", chk(bw, 1, credit=W) is not None)
        qw2 = hf.build(s, with_folds(250, 400), 2, open_slots=(1,))
        t("open fold: a hidden credit and a wire in one body pass",
          chk(qw2, 2, credit=[qw2["h"]["folds"][0], (hf.OPEN, 400)]) is None)
        t("open fold: refused, the two kinds swapped",
          chk(qw2, 2, credit=[(hf.OPEN, 250), qw2["h"]["folds"][1]]) is not None)
        try:
            hf.build(s, with_folds(250, 0), 1, open_slots=(1,))
            t("open fold: the payer side refuses an open slot at or past m", False)
        except PqError:
            t("open fold: the payer side refuses an open slot at or past m", True)
        t("D7: the filled slot equal to the credited note passes", chk(q1, 1, credit=(q1["h"]["folds"][0], None)) is None)
        t("D24: m = 1 with no credited note given is refused", chk(q1, 1, credit=(None, None)) is not None)
        t("D24: m = 1 with an empty credit list is refused", chk(q1, 1, credit=()) is not None)
        t("D24: m = 2 with only the first credited note is refused",
          chk(q2, 2, credit=(q2["h"]["folds"][0], None)) is not None)
        t("D24: m = 2 with credit None is refused", chk(q2, 2, credit=None) is not None)
        t("D24: m = 0 needs no credited note", chk(q0, 0, credit=()) is None)
        t("D7: a filled slot that is not the credited note is refused",
          chk(q1, 1, credit=(q2["h"]["folds"][1], None)) is not None)
        for name, mut in (("an extra key", lambda b: b.update(x=1)), ("17th value not 1", lambda b: b["s"].__setitem__(16, 2)),
                          ("a value p", lambda b: b["h"]["out"].__setitem__(0, P_KB)),
                          ("e of the wrong length", lambda b: b["e"].append(v8(1))),
                          ("16 statement values", lambda b: b["s"].pop())):
            b = copy.deepcopy(q1)
            mut(b)
            t(f"malformed ({name}) is refused", chk(b, 1) == "a malformed hidden step part")
        t("the account comes from the head: a head without one is refused",
          hf.check(s, None, beacon, index, epoch, fee, q1, 1, [q1['h']['folds'][0]]) is not None)
        qa = hf.build(s, payment(amount=7), 1)
        qb = hf.build(s, payment(amount=40_000), 1)
        t("field lengths do not depend on the amount", set(qa) == set(qb)
          and all(len(qa["h"][k]) == len(qb["h"][k]) for k in hf.KEYS_H) and len(qa["e"]) == len(qb["e"]))
        flat = [v for k in ("bal_c", "fc_c", "out") for v in qb["h"][k]] + [v for k in ("folds", "tags") for x in qb["h"][k] for v in x]
        t("no amount or balance among the public values", not ({40_000, 250, 50_000 + 250 - 40_000 - 2} & set(flat)))

        seed = {"account": "a", "index": 0, "epoch": 3, "beacon": "b", "genesis": True, "balance_c": "00"}
        nums_s = payment()
        nums_s[24:27] = [0, 3, 0]
        nums_s[27:35] = [0] * 8
        nums_s[35] = 0
        nums_s[36:52] = [0] * 16
        st_s, _, _ = s.statement(nums_s)
        t("link: a step from the seed head starts at its opendigest", hf.link(s, seed, st_s, acct, beacon) is None)
        t("link: refused, a seed step with another account", hf.link(s, seed, st_s, other, beacon) is not None)
        t("link: refused, a step from a non-seed hidden head with no predecessor",
          hf.link(s, dict(seed, index=5, genesis=False), q1["s"], acct, beacon) is not None)
        head5 = {"account": "a", "index": 5}
        prev = {"new_head": head5, "pq": q2}
        nxt = list(q1["s"])
        nxt[:8] = q2["s"][8:16]
        t("link: a step from a proven hidden predecessor's d_new passes", hf.link(s, head5, nxt, acct, beacon, prev) is None)
        t("link: refused, a step not starting at the predecessor's d_new",
          hf.link(s, head5, q1["s"], acct, beacon, prev) is not None)
        t("link: refused, a predecessor that went to another head",
          hf.link(s, head5, nxt, acct, beacon, {"new_head": {"account": "a", "index": 4}, "pq": q2}) is not None)
    finally:
        s.close()
    print(f"test_hiddenform: {ok} of {ok + len(fails)} passed")
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
