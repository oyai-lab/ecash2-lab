import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from ecash2.recursive.chain import BIN, HBIN, ChainProof, ChainStep
from ecash2.recursive.pq import BANKNOTE_CAP, PqError
from ecash2.recursive.test_chain import P, payment, refused

Q = int(os.environ.get("ECASH2_CHAIN_Q", "8"))
CAP = BANKNOTE_CAP

def hwm_kb(p) -> int:
    with open(f"/proc/{p.p.pid}/status") as f:
        return int(next(l for l in f if l.startswith("VmHWM")).split()[1])

def answer(f) -> str:
    try:
        f()
        return "ok"
    except PqError as e:
        return "err " + str(e)[:60]

def main(kind: str) -> int:
    binary = HBIN if kind == "hidden" else BIN
    d = tempfile.mkdtemp(prefix="pin_")
    pin = os.path.join(d, "chain.pin")
    ok = total = 0

    def t(name, cond):
        nonlocal ok, total
        total += 1
        ok += bool(cond)
        print(f"  {'PASS' if cond else 'FAIL'}  {name}")

    t0 = time.monotonic()
    payer = ChainStep(CAP, Q, binary=binary, pin_out=pin)
    full = ChainStep(CAP, Q, binary=binary)
    vp, vf = payer.verifiers(), full.verifiers()
    setup_s = time.monotonic() - t0
    t("payer wrote its pin file", os.path.exists(pin))
    t0 = time.monotonic()
    pc = ChainStep(CAP, Q, binary=binary, pinned=pin)
    vc = pc.verifiers()
    start_s = time.monotonic() - t0
    t(f"pinned checker started in {start_s:.3f} s (full setup {setup_s:.1f} s)", start_s < 5)
    t("same verifier artifacts: payer, full checker, pinned checker", vp == vf == vc)
    mem = (hwm_kb(payer), hwm_kb(full), hwm_kb(pc))
    t(f"pinned checker's peak memory {mem[2] / 1024:.0f} MB against the full checker's {mem[1] / 1024:.0f} MB",
      mem[2] < mem[1] / 4)

    n = len(vp) - 1 + 3
    bal, fc, pay_old = 9_000_000, 800, [0] * 8
    seed = end = c = None
    same = True
    rows = []
    for i in range(n):
        nums, bal2, fc2 = payment(i, bal, fc, pay_old, 1_000 + 13 * i, 300 if i % 3 == 2 else 0)
        c = payer.open("a", nums) if i == 0 else payer.next("a", nums)
        pay_old = payer.pay(nums)
        bal, fc = bal2, fc2
        seed = seed or c.statement[:8]
        end = c.statement[8:16]
        ts = time.monotonic()
        a1 = answer(lambda: pc.check(c, seed, end, i + 1))
        ct = time.monotonic() - ts
        a2 = answer(lambda: full.check(c, seed, end, i + 1))
        same &= a1 == a2 == "ok"
        rows.append((i + 1, c.stage, len(c.proof), round(ct * 1000, 1)))
    t(f"{n} chain proofs, stage -1 to S and on: pinned and full checker both accept each", same)
    print("   (payment, stage, bytes, pinned check ms):", rows)
    t("past the tower: last proof is at S", c.stage == len(vp) - 2)

    k = n
    flip = bytearray(c.proof)
    flip[len(flip) // 2] ^= 1
    other = list(seed)
    other[0] = (other[0] + 1) % P
    s_end = list(c.statement)
    s_end[9] = (s_end[9] + 1) % P
    faults = [
        ("a byte changed", ChainProof(c.stage, c.statement, bytes(flip)), seed, end, k),
        ("another seed", c, other, end, k),
        ("wrong count", c, seed, end, k + 1),
        ("end edited", ChainProof(c.stage, s_end, c.proof), seed, s_end[8:16], k),
        ("another stage claimed", ChainProof(c.stage - 1, c.statement, c.proof), seed, end, k),
    ]
    for name, cc, s8, e8, kk in faults:
        r1 = refused(lambda: pc.check(cc, s8, e8, kk))
        r2 = refused(lambda: full.check(cc, s8, e8, kk))
        t(f"refused by both: {name}", r1 and r2)

    nums, _, _ = payment(n, bal, fc, pay_old, 500)
    t("pinned checker refuses open", "checker only" in answer(lambda: pc.open("b", nums)))
    t("pinned checker refuses next", "checker only" in answer(lambda: pc.next("a", nums)))
    saved = payer.save("a")
    t("pinned checker refuses load", "checker only" in answer(lambda: pc.load("a", saved, seed, end, k)))
    t("pinned checker refuses save (holds nothing)", answer(lambda: pc.save("a")).startswith("err"))
    t("pinned checker still answers pay", pc.pay(nums) == payer.pay(nums))

    args = [binary, str(CAP), str(Q + 1), "--pinned", pin]
    r = subprocess.run(args, input="verifiers\n", capture_output=True, text=True, timeout=60)
    t("a pin file for another query count is refused (exit 2, no answer)",
      r.returncode == 2 and r.stdout == "" and "not for this process" in r.stderr)

    for p in (payer, full, pc):
        p.close()
    print(f"test_pinned {kind}, {Q} queries: {ok} of {total}")
    return 0 if ok == total else 1

if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "plain"))
