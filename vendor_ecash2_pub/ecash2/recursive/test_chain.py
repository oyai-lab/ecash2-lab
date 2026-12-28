import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from ecash2.recursive.chain import ChainProof, ChainStep
from ecash2.recursive.pq import PqError

P = 2**31 - 2**24 + 1
Q = int(os.environ.get("ECASH2_CHAIN_Q", "8"))

def v8(a):
    return [(a * 7919 + k * 104729) % P for k in range(8)]

def payment(i, bal, fc, pay_old, amount, fold=0):

    fee = 2
    bal_new = bal + fold - amount - (fee - 1)
    return (v8(70) + v8(71) + v8(72) + [i, 5, bal] + v8(100 + 2 * i) + [fc] + v8(101 + 2 * i) + pay_old
            + [5, bal_new] + v8(102 + 2 * i) + [fc - 1] + v8(103 + 2 * i) + [fee] + v8(400 + i) + [amount]
            + v8(500 + i) + [fold] + v8(600 + i) + [0] + v8(700 + i)), bal_new, fc - 1

def refused(f) -> bool:
    try:
        f()
        return False
    except PqError:
        return True

def main(binary=None, name="test_chain"):
    kw = {"binary": binary} if binary else {}
    payer, checker = ChainStep(queries=Q, **kw), ChainStep(queries=Q, **kw)
    ok = total = 0
    try:
        t = time.monotonic()
        vp, vc = payer.verifiers(), checker.verifiers()
        setup_s = time.monotonic() - t
        total += 1
        ok += vp == vc
        n_stages = len(vp) - 1
        bal, fc, pay_old = 9_000_000, 800, [0] * 8
        chain, seed, end, times = None, None, None, []
        n = n_stages + 3
        for i in range(n):
            nums, bal2, fc2 = payment(i, bal, fc, pay_old, 1_000 + 13 * i, 300 if i % 3 == 2 else 0)
            t = time.monotonic()
            chain = payer.open("acct", nums) if i == 0 else payer.next("acct", nums)
            step_s = time.monotonic() - t
            pay_old = payer.pay(nums)
            bal, fc = bal2, fc2
            if seed is None:
                seed = chain.statement[:8]
            end = chain.statement[8:16]
            t = time.monotonic()
            checker.check(chain, seed, end, i + 1)
            times.append((i + 1, chain.stage, step_s, time.monotonic() - t, len(chain.proof)))
        total += 1
        ok += chain.stage == n_stages - 1
        c, k = chain, n
        flip = bytearray(c.proof)
        flip[len(flip) // 2] ^= 1
        other = list(seed)
        other[0] = (other[0] + 1) % P
        s_end = list(c.statement)
        s_end[9] = (s_end[9] + 1) % P
        faults = [
            ("a byte changed", lambda: checker.check(ChainProof(c.stage, c.statement, bytes(flip)), seed, end, k)),
            ("another seed", lambda: checker.check(c, other, end, k)),
            ("wrong count", lambda: checker.check(c, seed, end, k + 1)),
            ("end edited", lambda: checker.check(ChainProof(c.stage, s_end, c.proof), seed, s_end[8:16], k)),
            ("stage claimed", lambda: checker.check(ChainProof(c.stage - 1, c.statement, c.proof), seed, end, k)),

            ("skipped head", lambda: payer.next("acct", payment(k + 1, bal, fc, pay_old, 10)[0])),

            ("old head again", lambda: payer.next("acct", payment(k - 1, bal, fc, pay_old, 10)[0])),
            ("no chain held", lambda: payer.next("nobody", payment(0, bal, fc, pay_old, 10)[0])),
        ]
        for what, f in faults:
            total += 1
            r = refused(f)
            ok += r
            print(f"  refused {what}: {r}")

        nums, _, _ = payment(k, bal, fc, pay_old, 77)
        c2 = payer.next("acct", nums)
        checker.check(c2, seed, c2.statement[8:16], k + 1)
        total += 1
        ok += 1
        print(f"{name}: {ok}/{total} passed; {n_stages} stages; setup of two processes {setup_s:.1f} s "
              f"(MEASURED, {Q} queries)")
        for cnt, st, ps, cs, b in times:
            print(f"  payment {cnt}: stage {st}, leaf+step {ps * 1e3:.0f} ms, check {cs * 1e3:.1f} ms, {b:,} bytes")
        if ok != total:
            sys.exit(1)
    finally:
        payer.close()
        checker.close()

if __name__ == "__main__":
    main()
