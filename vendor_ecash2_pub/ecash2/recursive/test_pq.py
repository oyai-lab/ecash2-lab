import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pq import PqError, PqStep

def v8(a):
    return [(a * 7919 + k * 104729) % (2**31 - 2**24 + 1) for k in range(8)]

def payment(amount=1000, bal_new=None, payee=None):
    old_bal, fc_old, fold, fee = 50_000, 100, 250, 3
    if bal_new is None:
        bal_new = old_bal + fold - amount - (fee - 1)
    return (v8(7) + v8(8) + v8(9) + [5, 3, old_bal] + v8(11) + [fc_old] + v8(12) + v8(13)
            + [3, bal_new] + v8(21) + [fc_old - 1] + v8(22) + [fee] + (v8(40) if payee is None else payee) + [amount] + v8(77)
            + [fold] + v8(5) + [0] + v8(6))

def main():
    ok = 0
    s = PqStep()
    try:
        t = time.monotonic()
        fut = s.prove_async(payment())
        st, proof = fut.result(timeout=60)
        took = time.monotonic() - t
        assert len(st) == 17 and s.check(st, proof), "valid proof must check"
        ok += 1
        st2 = list(st)
        st2[3] = (st2[3] + 1) % (2**31 - 2**24 + 1)
        assert not s.check(st2, proof), "changed statement must fail"
        ok += 1
        bad = bytearray(proof)
        bad[len(bad) // 2] ^= 1
        assert not s.check(st, bytes(bad)), "flipped byte must fail"
        ok += 1
        try:
            s.prove(payment(amount=60_000, bal_new=0))
            raise AssertionError("overspend must not prove")
        except PqError:
            ok += 1
        try:
            s.prove(payment()[:-1])
            raise AssertionError("short payment must be refused")
        except PqError:
            ok += 1

        st3, proof3 = s.prove(payment(amount=0, payee=[0] * 8))
        assert s.check(st3, proof3), "a fold-only payment must check"
        ok += 1
        try:
            s.prove(payment(amount=0))
            raise AssertionError("a zero output to a payee must not prove")
        except PqError:
            ok += 1
        print(f"test_pq: {ok}/7 passed; one proof in a thread {took * 1e3:.0f} ms, {len(proof):,} bytes (MEASURED)")
    finally:
        s.close()

if __name__ == "__main__":
    main()
