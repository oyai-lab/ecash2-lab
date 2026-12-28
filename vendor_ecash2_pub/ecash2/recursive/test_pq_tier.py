import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pq import PqError, PqStep, tier_spec

WIDE = (1 << 63) - 1
LAB = tier_spec([(1, 10_000_000), (10_000_000, 99_999_999), (100_000_000, 1_000_000_000)], 10, 20, 10_000, 30)
T2800 = tier_spec([(1, 9_999_999), (10_000_000, 99_999_999), (100_000_000, 999_999_999), (1_000_000_000, 2_800_000_000)],
                  10, 20, 10_000, 30)
START = 5_000_000_000

def v8(a):
    return [(a * 7919 + k * 104729) % (2**31 - 2**24 + 1) for k in range(8)]

def least(amount):
    return 10 + -(-amount // 500)

def payment(amount, fee):
    return (v8(7) + v8(8) + v8(9) + [5, 3, START] + v8(11) + [0] + v8(12) + v8(13)
            + [4, START - amount - fee] + v8(21) + [0] + v8(22) + [fee] + v8(40) + [amount] + v8(77)
            + [0] + v8(5) + [0] + v8(6))

def refused(f):
    try:
        f()
        return False
    except PqError:
        return True

def run(suite):
    ok = 0
    s = PqStep(WIDE, queries=8, suite=suite, tier="lab")
    plain = PqStep(WIDE, queries=8, suite=suite)
    try:
        n = payment(2_000_000, least(2_000_000))
        t = time.monotonic()
        st, proof = s.prove_async(n, 1).result(timeout=120)
        took = time.monotonic() - t
        assert s.check(st, proof), "a tier-1 line must check"
        ok += 1
        st1, _pay, _parts = s.statement(n, 1)
        st2, _pay2, _ = s.statement(n, 2)
        assert st1 == st and st2 != st, "the statement binds the stated tier"
        assert not s.check(st2, proof), "the proof is refused against another stated tier"
        ok += 2
        assert refused(lambda: s.prove(n)) and refused(lambda: s.statement(n)), "a tier leaf needs the tier"
        assert refused(lambda: plain.prove(n, 1)), "a step with no rule refuses a tier"
        ok += 2
        assert not plain.check(st, proof), "a step with no rule refuses a tier proof"
        pst, pproof = plain.prove(n)
        assert plain.check(pst, pproof) and not s.check(pst, pproof), "the tier checker refuses a legacy proof"
        ok += 2
        assert refused(lambda: s.prove(payment(2_000_000, 0), 0)), "D20: $2 on tier 0 at fee 0"
        assert refused(lambda: s.prove(payment(2_000_000, least(2_000_000) - 1), 1)), "under the least toll"
        assert refused(lambda: s.prove(payment(50_000_000, least(50_000_000)), 1)), "$50 is not in tier 1's band"
        ok += 3
        stb, pb = s.prove(payment(50_000_000, least(50_000_000)), 2)
        assert s.check(stb, pb), "$50 on tier 2"
        ok += 1
        spec = PqStep(WIDE, queries=8, suite=suite, tier=LAB)
        try:
            assert spec.verifier() == s.verifier(), "tier_spec of the lab figures is the lab rule"
            assert spec.check(st, proof)
        finally:
            spec.close()
        ok += 1
        assert refused(lambda: PqStep(WIDE, suite=suite, tier="lab x")), "a rule with a space is refused"
        ok += 1

        hd = [0] * 75
        assert all(refused(lambda t=t: s.headdigest(hd, t)) for t in (4, 2**15)), "headdigest: tier past the rule"
        assert refused(lambda: s.opennew([0] * 88, 4)) and refused(lambda: s.prove(n, 4)), "opennew, prove: tier 4"
        assert s.headdigest(hd, 0) != s.headdigest(hd, 3)
        ok += 1

        t28 = PqStep(WIDE, queries=8, suite=suite, tier=T2800)
        try:
            a = 2_800_000_000
            st28, p28 = t28.prove(payment(a, least(a)), 4)
            assert t28.check(st28, p28), "$2,800 on tier 4"
            assert refused(lambda: t28.prove(payment(a + 1, least(a + 1)), 4)), "$2,800.000001 on tier 4"
            assert refused(lambda: t28.prove(payment(a, least(a) - 1), 4)), "$2,800 under the least toll"
        finally:
            t28.close()
        ok += 1
    finally:
        s.close()
        plain.close()
    print(f"{suite}: {ok} of 15 pass; tier-1 prove (8 queries, in a thread) {took * 1000:.0f} ms")
    return ok

if __name__ == "__main__":
    total = run("p2") + run("b3")
    print(f"test_pq_tier: {total} of 30")
    sys.exit(0 if total == 30 else 1)
