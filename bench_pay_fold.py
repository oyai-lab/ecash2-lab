"""Mode 1 and mode 1.5: open accounts, N payments, then a fold of k credits; median wall times. Run from a plab dir."""
import sys, time, statistics, os
sys.path.insert(0, os.getcwd())
from protocol_lab.kernel import Kernel, Mode
from pl10_ecash2.roles import Pl10Run, pl10_specs
def run(mode, N=12, K=4):
    r = Pl10Run(); k = Kernel(pl10_specs(r), ["h0","h1"], clock=lambda:0.0)
    for m in ([Mode.M1_5] if mode=="1.5" else []): k.transition(m)
    beat = lambda w: k.heartbeat("control", work=w)
    W = k.roles["wallet"]
    assert beat(W.open_accounts(["shop"]+[f"p{i}" for i in range(N)]))["ok"]
    pay=[]
    for i in range(N):
        t=time.perf_counter(); o=beat(W.pay(f"p{i}","shop",1000)); pay.append(time.perf_counter()-t); assert o["ok"], o
    t=time.perf_counter(); o=beat(W.fold("shop",K)); f=time.perf_counter()-t; assert o["ok"] and o.get("folded")==K, o
    for x in list(k.roles.values()):
        try: x.stop()
        except Exception: pass
    r.close()
    return statistics.median(pay), f
for mode in ("1","1.5"):
    for rep in range(3):
        p,f = run(mode); print(f"mode {mode} rep {rep}: payment median {p*1000:.1f} ms, fold of 4 {f*1000:.1f} ms", flush=True)
