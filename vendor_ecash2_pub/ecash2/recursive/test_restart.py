import json
import os
import shutil
import sys
import tempfile
import types

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import default_params
from ecash2.recursive import chainhook
from ecash2.recursive.pq import PqError

ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

class _Proc:

    def __init__(self):
        self.held = {}
        self.loads = 0

    def open(self, h, nums):
        self.held[h] = 1
        return chainhook.ChainProofCls(None, [7] * 8 + [9] * 8 + [1], b"\x01")

    def next(self, h, nums):
        if h not in self.held:
            raise PqError("no chain proof held for this account")
        self.held[h] += 1
        return chainhook.ChainProofCls(0, [7] * 8 + [9] * 8 + [self.held[h]] + [0] * 8, b"\x02")

    def save(self, h):
        if h not in self.held:
            raise PqError("no chain proof held for this account")

        n = self.held[h]
        seed = list(chainhook.SEEDS.get(ACCT, [7] * 8))
        end = list(chainhook.HEADS.get((ACCT, n), [9] * 8))
        return (0, seed + end + [n] + [0] * 8, bytes([n]))

    def load(self, h, saved, seed8, end8, count):
        stage, stmt, b = saved
        if b == b"BAD" or stmt[16] != count:
            raise PqError("check: does not verify")
        self.held[h] = count
        self.loads += 1

    def check(self, *a):
        return None

PROC = _Proc()
chainhook.proc = lambda role, hidden=False: PROC
ACCT = "acct-restart"

def body(old, epoch):
    return {"old_head": {"account": ACCT, "index": old, "epoch": epoch - 1},
            "new_head": {"account": ACCT, "index": old + 1, "epoch": epoch}, "epoch": epoch - 1,
            "pq": {"s": list(range(8)) * 2 + [1]}}

def wallet(P, last=None):
    return types.SimpleNamespace(account=ACCT, P=P, last=last)

def fresh():
    PROC.held.clear()
    chainhook.DISK.clear()
    chainhook.ENDS.pop(ACCT, None)
    chainhook.SEEDS[ACCT] = tuple(range(8))
    for i in range(0, 80):
        chainhook.HEADS[(ACCT, i)] = tuple(range(8))
        chainhook.CHAINS[(ACCT, i)] = object()

def run_payer(w, n, start_old=0, start_ep=1, prev=None):

    whys = []
    for k in range(n):
        old = start_old + k
        b = body(old, start_ep + k)
        if old == 0:
            b["old_head"]["genesis"] = True
        chainhook.claim(w, b)
        c = types.SimpleNamespace(body=b, prev=prev)
        whys.append(chainhook.check(w.P, c))
        chainhook.commit(w.P, c)
        chainhook.step(w, c, [0] * 107)
        chainhook._queue(w).wait_for(old + 1, timeout=5)
        if chainhook._queue(w).active:
            _on_disk(old + 1)
        w.last = c
        prev = c
    return whys, prev

def _on_disk(m, timeout=5.0):

    import time
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout:
        st = chainhook.DISK.get(ACCT)
        if st is not None and st["m"] >= m and not st["todo"]:
            return
        time.sleep(0.005)

def settings():
    for label, lag, E in (("rule off, lag none", None, None), ("rule on E 2, lag none", None, 2),
                          ("rule off, lag 4", 4, None), ("rule on E 2, lag 4", 4, 2)):
        yield label, default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=lag, recursive_progress=E)

def main():
    for label, P in settings():

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 6)
        t(f"{label}: 6 payments by the running wallet accepted", all(x is None for x in whys))
        t(f"{label}: the state is on the payer's disk (head 6)", chainhook.DISK[ACCT]["m"] == 6
          and chainhook.DISK[ACCT]["proof"] is not None)
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 4, start_old=6, start_ep=7, prev=prev)
        t(f"{label}: restarted wallet (store) accepted 4 of 4", all(x is None for x in whys2))
        t(f"{label}: restarted wallet's claims never fall back",
          all(c.body["pq"]["c"] >= prev.body["pq"]["c"] for c in [prev2]) and prev2.body["pq"]["c"] >= 6)
        t(f"{label}: restarted wallet's chain kept stepping (head 10)", chainhook._queue(w2).m == 10)
        t(f"{label}: no open end", ACCT not in chainhook.ENDS and "x" not in prev2.body["pq"])

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 3)
        st = chainhook.DISK[ACCT]
        st["todo"] = [[3, False, [0] * 107]]
        st_m = st["m"]
        PROC.held.clear()
        b = body(3, 4)
        c = types.SimpleNamespace(body=b, prev=prev)
        b["pq"]["c"] = prev.body["pq"]["c"]
        if P.recursive_progress is not None:
            b["pq"]["ce"] = prev.body["pq"]["ce"]
        chainhook.commit(P, c)
        w2 = wallet(P, last=c)
        qq = chainhook._queue(w2)
        qq.wait_for(4, timeout=5)
        t(f"{label}: a step queued before the restart runs after it (head {st_m} to 4)", qq.m == 4)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 5)
        chainhook.DISK.clear()
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 3, start_old=5, start_ep=6, prev=prev)
        t(f"{label}: no store: 3 of 3 accepted", all(x is None for x in whys2))
        t(f"{label}: no store: ends openly (claim 0, x 1)", prev2.body["pq"].get("c") == 0
          and prev2.body["pq"].get("x") == 1)
        t(f"{label}: no store: the end is recorded at head 5", chainhook.ENDS.get(ACCT, (None,))[0] == 5)
        b = body(8, 9)
        b["pq"]["c"] = 3
        if P.recursive_progress is not None:
            b["pq"]["ce"] = 9
        t(f"{label}: after the open end a claim above 0 is refused",
          chainhook.check(P, types.SimpleNamespace(body=b, prev=prev2)) is not None)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        chainhook.DISK[ACCT]["proof"][2] = b"BAD".hex()
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 2, start_old=4, start_ep=5, prev=prev)
        t(f"{label}: damaged saved proof: 2 of 2 accepted, chain ended openly",
          all(x is None for x in whys2) and prev2.body["pq"].get("x") == 1)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 3)
        for name, edit in (("x with a claim above 0", {"c": 2, "x": 1}), ("x of 2", {"c": 0, "x": 2}),
                           ("x as True", {"c": 0, "x": True}), ("claim dropped without x", {"c": 0})):
            b = body(3, 4)
            b["pq"].update(edit)
            if P.recursive_progress is not None:
                b["pq"]["ce"] = 4
            why = chainhook.check(P, types.SimpleNamespace(body=b, prev=prev))
            t(f"{label}: refused: {name}", why is not None)

        import copy
        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 3)
        snap = copy.deepcopy(chainhook.DISK[ACCT])
        whys, prev = run_payer(w1, 5, start_old=3, start_ep=4, prev=prev)
        stale = prev.body["pq"]["c"] > snap["m"]
        chainhook.DISK[ACCT] = snap
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 3, start_old=8, start_ep=9, prev=prev)
        t(f"{label}: D54a stale store (head {snap['m']} under claim {prev.body['pq']['c']}): 3 of 3 accepted, "
          f"ended openly", stale and all(x is None for x in whys2) and chainhook.ENDS.get(ACCT, (None,))[0] == 8)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 3)
        prev.body["pq"]["c"] = 0
        if P.recursive_progress is not None:
            prev.body["pq"]["ce"] = 1
        chainhook.DISK.clear()
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 3, start_old=3, start_ep=20, prev=prev)
        t(f"{label}: D54b no store, last claim 0, epochs later: 3 of 3 accepted, ended openly",
          all(x is None for x in whys2) and whys2 and prev2.body["pq"].get("x") == 1)

        fresh()
        del chainhook.SEEDS[ACCT]
        prev = types.SimpleNamespace(body=body(2, 19), prev=None)
        prev.body["pq"]["c"] = 0
        if P.recursive_progress is not None:
            prev.body["pq"]["ce"] = 1
        b = body(3, 20)
        b["pq"]["c"] = 0
        if P.recursive_progress is not None:
            b["pq"]["ce"] = 1
        t(f"{label}: D54d no seed, claim 0, 19 epochs on: accepted",
          chainhook.check(P, types.SimpleNamespace(body=b, prev=prev)) is None)
        chainhook.SEEDS[ACCT] = tuple(range(8))
        if P.recursive_progress is not None:
            t(f"{label}: D54d control: with a seed the same claim is refused",
              chainhook.check(P, types.SimpleNamespace(body=b, prev=prev)) is not None)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        chainhook.DISK[ACCT]["proof"][1][:8] = [99] * 8
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 2, start_old=4, start_ep=5, prev=prev)
        t(f"{label}: D54e foreign store: not loaded ({PROC.loads} loads), 2 of 2 accepted, ended openly",
          all(x is None for x in whys2) and prev2.body["pq"].get("x") == 1)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 3)
        snap = copy.deepcopy(chainhook.DISK[ACCT])
        whys, prev = run_payer(w1, 1, start_old=3, start_ep=4, prev=prev)
        by_one = prev.body["pq"]["c"] == snap["m"] == 3 and not snap["todo"]
        chainhook.DISK[ACCT] = snap
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 3, start_old=4, start_ep=5, prev=prev)
        t(f"{label}: D55a store stale by one (head {snap['m']} = last claim, step 3 to 4 missing): 3 of 3 accepted, "
          f"ended openly at head 4", by_one and all(x is None for x in whys2) and prev2.body["pq"].get("x") == 1
          and chainhook.ENDS.get(ACCT, (None,))[0] == 4)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 3)
        snap = copy.deepcopy(chainhook.DISK[ACCT])
        whys, prev = run_payer(w1, 1, start_old=3, start_ep=4, prev=prev)
        cur = copy.deepcopy(chainhook.DISK[ACCT])
        cur.update(m=snap["m"], todo=[[3, False, [0] * 107]], proof=snap["proof"])
        chainhook.DISK[ACCT] = cur
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 3, start_old=4, start_ep=5, prev=prev)
        t(f"{label}: D55a control: with the step queued in the store, 3 of 3 accepted, no open end, chain to head 7",
          all(x is None for x in whys2) and "x" not in prev2.body["pq"] and chainhook._queue(w2).m == 7)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        own = copy.deepcopy(w1._rc_own)
        t(f"{label}: D55c the wallet kept its own seed and head digests at join",
          own["seed"] == tuple(range(8)) and own["heads"].get(4) == tuple(range(8)))
        PROC.held.clear()
        fb = chainhook.STATS.get("own_fallback", 0)
        w2 = wallet(P, last=prev)
        w2._rc_own = own
        whys2, prev2 = run_payer(w2, 2, start_old=4, start_ep=5, prev=prev)
        t(f"{label}: D55c restored against the wallet's own record (no fallback), 2 of 2 accepted, no open end",
          all(x is None for x in whys2) and "x" not in prev2.body["pq"]
          and chainhook.STATS.get("own_fallback", 0) == fb)
        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        w2._rc_own = {"seed": (5,) * 8, "heads": dict(w1._rc_own["heads"])}
        whys2, prev2 = run_payer(w2, 2, start_old=4, start_ep=5, prev=prev)
        t(f"{label}: D55c a store matching SEEDS but not the wallet's own seed is not used: 2 of 2 accepted, ended "
          f"openly", all(x is None for x in whys2) and prev2.body["pq"].get("x") == 1)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        b = body(4, 5)
        del b["pq"]
        chainhook.outside(w1)
        c = types.SimpleNamespace(body=b, prev=prev)
        chainhook.commit(P, c)
        w1.last, prev = c, c
        whys2, prev2 = run_payer(w1, 3, start_old=5, start_ep=6, prev=prev)
        t(f"{label}: D56a after a payment outside the leaf: 3 of 3 accepted, claim 0 with x 1 on each",
          all(x is None for x in whys2) and prev2.body["pq"].get("c") == 0 and prev2.body["pq"].get("x") == 1
          and chainhook.ENDS.get(ACCT, (None,))[0] == 4)
        PROC.held.clear()
        w2 = wallet(P, last=prev2)
        whys3, prev3 = run_payer(w2, 2, start_old=8, start_ep=9, prev=prev2)
        t(f"{label}: D56a the end stays made after a restart: 2 of 2 accepted, x 1",
          all(x is None for x in whys3) and prev3.body["pq"].get("x") == 1 and prev3.body["pq"].get("c") == 0)

        for after in ("the outside body", "an ended body after it"):
            fresh()
            w1 = wallet(P)
            whys, prev = run_payer(w1, 4)
            stale = json.loads(json.dumps(chainhook.DISK[ACCT]))
            b = body(4, 5)
            del b["pq"]
            chainhook.outside(w1)
            c = types.SimpleNamespace(body=b, prev=prev)
            chainhook.commit(P, c)
            w1.last, prev = c, c
            start = 5
            if after != "the outside body":
                whys1, prev = run_payer(w1, 1, start_old=5, start_ep=6, prev=prev)
                start = 6
            chainhook.DISK[ACCT] = stale
            PROC.held.clear()
            w2 = wallet(P, last=prev)
            whys2, prev2 = run_payer(w2, 2, start_old=start, start_ep=start + 1, prev=prev)
            t(f"{label}: D56t3 a store from before the outside payment, last certificate {after}: not used, 2 of 2 "
              f"accepted, claim 0 with x 1", all(x is None for x in whys2) and prev2.body["pq"].get("x") == 1
              and prev2.body["pq"].get("c") == 0 and chainhook.STATS.get("stale_after_end", 0) > 0)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        real_pl = chainhook._persist_locked

        def full(qq, proof):
            raise OSError(28, "No space left on device (test stand-in)")
        chainhook._persist_locked = full
        raised, nf0 = None, chainhook.STATS.get("write_failed", 0)
        try:
            whys1, prev = run_payer(w1, 1, start_old=4, start_ep=5, prev=prev)
        except BaseException as e:
            raised, whys1 = e, ["raised"]
        finally:
            chainhook._persist_locked = real_pl
        t(f"{label}: D56t2 writes fail during a payment: nothing raised, accepted, failures counted",
          raised is None and all(x is None for x in whys1) and chainhook.STATS.get("write_failed", 0) > nf0)
        stale = json.loads(json.dumps(chainhook.DISK[ACCT]))
        whys2, prev2 = run_payer(w1, 2, start_old=5, start_ep=6, prev=prev)
        st = chainhook.DISK[ACCT]
        t(f"{label}: D56t2 disk back: 2 of 2 accepted, no open end, chain at head 7, store current with its proof",
          all(x is None for x in whys2) and "x" not in prev2.body["pq"] and chainhook._queue(w1).m == 7
          and st["m"] == 7 and st.get("proof") is not None and not chainhook._queue(w1).unsaved)
        chainhook.DISK[ACCT] = stale
        PROC.held.clear()
        w2 = wallet(P, last=prev2)
        whys3, prev3 = run_payer(w2, 2, start_old=7, start_ep=8, prev=prev2)
        t(f"{label}: D56t2 restart with the store from before the failure: 2 of 2 accepted, ended openly",
          all(x is None for x in whys3) and prev3.body["pq"].get("x") == 1)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        b = body(4, 5)
        del b["pq"]
        chainhook.outside(w1)
        out = types.SimpleNamespace(body=b, prev=prev)
        chainhook.commit(P, out)
        w1.last = out
        whys2, prev2 = run_payer(w1, 2, start_old=5, start_ep=6, prev=out)
        chainhook.ENDS.pop(ACCT, None)
        hon = types.SimpleNamespace(body=json.loads(json.dumps(prev2.body)), prev=prev2.prev)
        f1 = types.SimpleNamespace(body=json.loads(json.dumps(prev2.body)), prev=prev2.prev)
        f1.body["pq"].pop("x")
        b2 = body(5, 6)
        b2["pq"]["c"] = 4
        if P.recursive_progress is not None:
            b2["pq"]["ce"] = 6
        f2 = types.SimpleNamespace(body=b2, prev=out)
        w_1, w_2, w_h = chainhook.check(P, f1), chainhook.check(P, f2), chainhook.check(P, hon)
        t(f"{label}: D55b no end recorded: x dropped after x refused ({w_1}); claim 4 right after the outside body "
          f"refused ({w_2}); the honest body checks",
          w_1 is not None and "D55b" in w_1 and w_2 is not None and "D55b" in w_2 and w_h is None)

        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        b = body(4, 5)
        del b["pq"]
        chainhook.outside(w1)
        out = types.SimpleNamespace(body=b, prev=prev)
        chainhook.commit(P, out)
        w1.last = out
        whys2, prev2 = run_payer(w1, 2, start_old=5, start_ep=6, prev=out)
        k1b = body(5, 6)
        k1b["pq"]["c"] = 0
        if P.recursive_progress is not None:
            k1b["pq"]["ce"] = 6
        k1 = types.SimpleNamespace(body=k1b, prev=out)

        def k2(c):
            b2 = body(6, 7)
            b2["pq"]["c"] = c
            if P.recursive_progress is not None:
                b2["pq"]["ce"] = 7
            return types.SimpleNamespace(body=b2, prev=k1)
        res = {}
        for ends in (True, False):
            kept = chainhook.ENDS.get(ACCT)
            if not ends:
                chainhook.ENDS.pop(ACCT, None)
            res[ends] = (chainhook.check(P, k1), chainhook.check(P, k2(4)), chainhook.check(P, k2(1)),
                         chainhook.check(P, prev2.prev), chainhook.check(P, prev2))
            if kept is not None:
                chainhook.ENDS[ACCT] = kept
        lagged = P.recursive_lag is not None
        t(f"{label}: D57a K1 (claim 0, no x, right after the outside body) refused with and without the end record "
          f"({res[False][0]})", all(r[0] is not None and "D57a" in r[0] for r in res.values()))
        t(f"{label}: D57a K2, K3 after K1 refused with the end record (D16b)",
          res[True][1] is not None and res[True][2] is not None)
        if lagged:
            t(f"{label}: D57a K2, K3 after K1 refused without the end record ({res[False][1]})",
              all(w is not None and "D57a" in w for w in res[False][1:3]))
        t(f"{label}: D57a honest bodies after the end (x 1) check with and without the end record",
          all(r[3] is None and r[4] is None for r in res.values()) and all(x is None for x in whys2)
          and prev2.body["pq"].get("x") == 1)

        fresh()
        chainhook.SEEDS.pop(ACCT, None)
        w3 = wallet(P)
        b0 = body(2, 3)
        del b0["pq"]
        o3 = types.SimpleNamespace(body=b0, prev=None)
        chainhook.commit(P, o3)
        w3.last = o3
        whys3, prev3 = run_payer(w3, 2, start_old=3, start_ep=4, prev=o3)
        t(f"{label}: D57a an account that owed no chain pays after its body outside the leaf: 2 of 2 accepted, x 1",
          all(x is None for x in whys3) and prev3.body["pq"].get("x") == 1 and prev3.prev.body["pq"].get("x") == 1)
        chainhook.SEEDS[ACCT] = tuple(range(8))

    import time as _t
    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None)
    fresh()
    w1 = wallet(P)
    whys, prev = run_payer(w1, 4)
    PROC.held.clear()
    real_load = PROC.load

    def slow_load(*a):
        _t.sleep(2.0)
        return real_load(*a)
    PROC.load = slow_load
    try:
        w2 = wallet(P, last=prev)
        b = body(4, 5)
        t0 = _t.monotonic()
        chainhook.claim(w2, b)
        dt = _t.monotonic() - t0
        c = types.SimpleNamespace(body=b, prev=prev)
        why = chainhook.check(P, c)
        t(f"D54g: first claim after a restart does not wait for the load ({dt * 1000:.1f} ms; claim "
          f"{b['pq']['c']}), accepted", dt < 0.5 and why is None and b["pq"]["c"] == 4 and "x" not in b["pq"])
        qq = chainhook._queue(w2)
        with qq.cv:
            qq.cv.wait_for(lambda: not qq.loading, 10)
        t("D54g: the load finished in the queue's thread", not qq.loading and not qq.ended and 4 in PROC.held.values())
    finally:
        PROC.load = real_load

    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None)
    d = tempfile.mkdtemp(prefix="chainstore")
    try:
        chainhook.STORE_DIR = d
        fresh()
        w1 = wallet(P)
        whys, prev = run_payer(w1, 4)
        files = os.listdir(d)

        t("files: a state file and a proof file, each written whole",
          sorted(f.split(".", 1)[1] for f in files) == ["json", "proof.json"])
        st = json.load(open(os.path.join(d, [f for f in files if not f.endswith(".proof.json")][0])))
        pf = json.load(open(os.path.join(d, [f for f in files if f.endswith(".proof.json")][0])))
        t("files: the state holds head 4 and no proof; the proof file holds the proof",
          st["m"] == 4 and "proof" not in st and pf["proof"] is not None)
        chainhook.DISK.clear()
        PROC.held.clear()
        w2 = wallet(P, last=prev)
        whys2, prev2 = run_payer(w2, 2, start_old=4, start_ep=5, prev=prev)
        t("files: restarted wallet read its file, 2 of 2 accepted, no open end",
          all(x is None for x in whys2) and "x" not in prev2.body["pq"] and prev2.body["pq"]["c"] >= 4)
    finally:
        chainhook.STORE_DIR = None
        shutil.rmtree(d, ignore_errors=True)

    print(f"\n{ok} of {ok + len(fails)} passed")
    if fails:
        print("FAILED: " + "; ".join(fails))
        sys.exit(1)

if __name__ == "__main__":
    main()
