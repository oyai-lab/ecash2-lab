import os
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
OK = []
BAD = []

def t(name, cond):
    (OK if cond else BAD).append(name)
    print(("ok   " if cond else "FAIL ") + name, flush=True)

class _P:
    def __init__(self):
        self.lock = threading.Lock()

def part1():
    from . import hook
    ps = [_P(), _P(), _P()]
    t("pick: none busy gives the first", hook.pick(ps) is ps[0])
    ps[0].lock.acquire()
    t("pick: the first busy gives the second", hook.pick(ps) is ps[1])
    ps[1].lock.acquire()
    ps[2].lock.acquire()
    got = {id(hook.pick(ps)) for _ in range(6)}
    t("pick: all busy, each in turn", got == {id(p) for p in ps})
    for p in ps:
        p.lock.release()

def part2():
    from . import hook
    t("default: one checker process (CHECKER_PROCS 1)", hook.CHECKER_PROCS == 1)

def part3():

    env = dict(os.environ, ECASH2_CHECKER_PROCS="2")
    r = subprocess.run([sys.executable, "-m", "ecash2.recursive.test_pool", "child"], env=env,
                       cwd=os.path.join(HERE, "..", ".."), capture_output=True, text=True, timeout=900)
    print(r.stdout, r.stderr[-2000:], flush=True)
    t("pool of 2: child passed", r.returncode == 0 and "CHILD OK" in r.stdout)

def child():
    from . import hook
    from .pq import PqStep
    assert hook.CHECKER_PROCS == 2
    a = hook.proc("checker")
    a.lock.acquire()
    b = hook.proc("checker")
    a.lock.release()
    print("two processes:", a is not b, flush=True)
    assert a is not b
    pool = hook._procs[("pool", "checker")]
    assert len(pool) == 2 and all(isinstance(q, PqStep) for q in pool)

    va, vb = a.verifier(), b.verifier()
    print("same verifier:", va == vb, flush=True)
    assert va == vb

    from .test_pq import payment
    st, proof = hook.proc("payer").prove(payment())
    bad = bytearray(proof)
    bad[len(bad) // 2] ^= 1
    st2 = list(st)
    st2[0] = (st2[0] + 1) % (2**31 - 2**24 + 1)
    for i, q in enumerate(pool):
        assert q.check(st, proof), f"good proof in process {i}"
        assert not q.check(st2, proof), f"edited statement in process {i}"
        assert not q.check(st, bytes(bad)), f"edited proof in process {i}"
    print("same answers in both processes: True", flush=True)

    held = {}

    def run(q, k):
        q.check(st, proof)
        held[k] = q.held.s
    th = [threading.Thread(target=run, args=(q, i)) for i, q in enumerate(pool)]
    for x in th:
        x.start()
    for x in th:
        x.join()
    print("held side by side (s):", {k: round(v, 4) for k, v in held.items()}, flush=True)
    assert len(held) == 2
    hook.close_all()
    print("CHILD OK", flush=True)

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "child":
        child()
        sys.exit(0)
    part1()
    part2()
    if os.path.exists(os.path.join(HERE, "native", "target", "release", "pqstep")):
        part3()
    else:
        print("skip part 3: native not built", flush=True)
    print(f"{len(OK)} of {len(OK) + len(BAD)}", flush=True)
    sys.exit(1 if BAD else 0)
