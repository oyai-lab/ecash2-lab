import os
import shutil
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import chainhook, hook

ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def main():
    store = tempfile.mkdtemp(prefix="diskfail", dir=os.environ.get("SP"))
    chainhook.STORE_DIR = store
    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None, wire_cap_86=False,
                       wire_cap_stakes=False, tier_pools=False)
    chainhook.warm(P)
    L = Lab(P, seats=int(os.environ.get("LAB_SEATS", "400")), seed=57, stake=10**12)
    a, b = L.open_account("a57", 20_000_000), L.open_account("b57", 0)
    for i in range(3):
        a.pay([{"payee": b.account, "amount": 1000 + i}])
    qq = chainhook._queue(a)
    qq.wait_for(10**9, timeout=600)
    real = chainhook._write_whole
    n = {"k": 0}

    def full(path, obj):
        n["k"] += 1
        raise OSError(28, "No space left on device (test stand-in)")
    chainhook._write_whole = full
    err, c = None, None
    try:
        c = a.pay([{"payee": b.account, "amount": 5000}])
        qq.wait_for(10**9, timeout=600)
    except BaseException as e:
        err = e
    finally:
        chainhook._write_whole = real
    t(f"disk full during a payment: nothing raised ({err}), accepted, {n['k']} writes failed and were counted",
      err is None and c is not None and getattr(a, "accept_error", None) is None and n["k"] > 0
      and chainhook.STATS.get("write_failed", 0) >= n["k"] and qq.unsaved)
    cs = []
    for i in range(2):
        try:
            cs.append(a.pay([{"payee": b.account, "amount": 6000 + i}]))
        except BaseException as e:
            print("raised:", e, flush=True)
            cs.append(None)
    good = all(x is not None for x in cs) and getattr(a, "accept_error", None) is None
    t("disk back: the next 2 payments accepted, no open end, the claim rises",
      good and all("x" not in x.body["pq"] for x in cs) and cs[-1].body["pq"]["c"] >= cs[0].body["pq"]["c"] > 0)
    qq.wait_for(10**9, timeout=600)
    import time
    time.sleep(0.5)
    st = chainhook._read_disk(a.account) if a.account not in chainhook.DISK else chainhook.DISK[a.account]
    t(f"the store is current again (head {st and st.get('m')}, chain at {qq.m}) with its proof",
      st is not None and st.get("m") == qq.m and st.get("proof") is not None and not qq.unsaved)
    chainhook.close_all()
    hook.close_all()
    shutil.rmtree(store, ignore_errors=True)
    print(f"\n{ok} of {ok + len(fails)} passed")
    if fails:
        print("FAILED: " + "; ".join(fails))
        sys.exit(1)

if __name__ == "__main__":
    main()
