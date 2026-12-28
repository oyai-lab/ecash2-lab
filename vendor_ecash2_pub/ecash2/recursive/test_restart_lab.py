import os
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import chainhook, hook
from ecash2.recursive.pq import PqError

SEATS = int(os.environ.get("LAB_SEATS", "400"))
LAB_SETTING = dict(wire_cap_86=False, wire_cap_stakes=False, tier_pools=False)
HIDDEN = "hidden" in sys.argv[1:]
if HIDDEN:
    LAB_SETTING = dict(LAB_SETTING, hidden_amounts=True, pq_hidden_form=True)
ROLE = "hpayer" if HIDDEN else "payer"
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def restart_payer(a):

    if os.environ.get("NO_RESTART"):
        return
    with chainhook._lock:
        p = chainhook._procs.pop(ROLE, None)
    if p is not None:
        p.close()
    a.__dict__.pop("_rc_q", None)

def settle(a, head):

    qq = a.__dict__["_rc_q"]
    m = qq.wait_for(head, timeout=600)
    t0 = time.monotonic()
    while time.monotonic() - t0 < 30:
        st = chainhook.DISK.get(a.account)
        if st is not None and st["m"] >= m and not st["todo"]:
            break
        time.sleep(0.01)
    return m

def pays(a, b, n, base):
    k = 10_000 if HIDDEN else 1
    return [a.pay([{"payee": b.account, "amount": (base + i) * k}]) for i in range(n)]

def main():
    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None, **LAB_SETTING)
    chainhook.warm(P)
    L = Lab(P, seats=SEATS, seed=71, stake=10**12)
    a, b = L.open_account("a71", 500_000_000 if HIDDEN else 20_000_000), L.open_account("b71", 0)

    c1 = pays(a, b, 3, 1000)
    t("before: 3 payments accepted", all(c is not None for c in c1) and getattr(a, "accept_error", None) is None)
    h1 = c1[-1].body["new_head"]["index"]
    m = settle(a, h1)
    st = chainhook.DISK.get(a.account)
    t(f"before: the chain reached head {h1} and is on the payer's disk", m == h1 and st and st["m"] == h1
      and st["proof"])
    size = len(bytes.fromhex(st["proof"][2]))
    h = chainhook._handle(a.account)
    ts = []
    for _ in range(3):
        t0 = time.monotonic()
        chainhook.proc("payer", HIDDEN).save(h)
        ts.append(time.monotonic() - t0)
    restart_payer(a)
    t0 = time.monotonic()
    chainhook.proc("payer", HIDDEN).verifiers()
    t_setup = time.monotonic() - t0
    t0 = time.monotonic()
    qq = chainhook._queue(a)
    t_load = time.monotonic() - t0
    print(f"restored: head {qq.m}, active {qq.active}, ended {qq.ended}, restored {chainhook.STATS.get('restored')}",
          flush=True)
    t(f"restart: state restored (head {h1}, active), not ended", qq.m == h1 and qq.active and not qq.ended)
    own = a.__dict__.get("_rc_own") or {}
    t("D55c: restored against the wallet's own certified digests (no lab fallback), which match the certified bodies",
      chainhook.STATS.get("own_fallback", 0) == 0 and own.get("seed") == chainhook.SEEDS.get(a.account)
      and own.get("heads", {}).get(h1) == chainhook.HEADS.get((a.account, h1)))
    lt = []
    for _ in range(3):
        sv = chainhook._read_disk(a.account)["proof"]
        t1 = time.monotonic()
        chainhook.proc("payer", HIDDEN).load("probe-load", (None if sv[0] < 0 else sv[0], sv[1], bytes.fromhex(sv[2])),
                                     sv[1][:8], sv[1][8:16], h1)
        lt.append(time.monotonic() - t1)
    c2 = pays(a, b, 3, 2000)
    t("restart: 3 more payments accepted", all(c is not None for c in c2) and getattr(a, "accept_error", None) is None)
    t("restart: no claim falls back", min(c.body["pq"]["c"] for c in c2) >= max(c.body["pq"]["c"] for c in c1))
    t("restart: no open end", all("x" not in c.body["pq"] for c in c2) and a.account not in chainhook.ENDS)
    h2 = c2[-1].body["new_head"]["index"]
    m = settle(a, h2)
    t(f"restart: the chain stepped on from the saved proof to head {h2}", m == h2)
    last = pays(a, b, 1, 3000)[0]
    t(f"restart: the next payment claims head {h2} or more and checks at a checker",
      last.body["pq"]["c"] >= h2 and hook.check(P, last) is None)
    print(f"saved chain proof {size} bytes; save {min(ts) * 1e3:.1f} to {max(ts) * 1e3:.1f} ms; "
          f"restore {t_load * 1e3:.1f} ms; load alone {min(lt) * 1e3:.1f} to {max(lt) * 1e3:.1f} ms; "
          f"new process setup {t_setup:.1f} s (MEASURED, q "
          f"{os.environ.get('ECASH2_CHAIN_Q', 'default')}{', hiding chain' if HIDDEN else ''})", flush=True)

    settle(a, last.body["new_head"]["index"])
    st = chainhook.DISK[a.account]
    raw = bytearray(bytes.fromhex(st["proof"][2]))
    raw[len(raw) // 2] ^= 1
    try:
        chainhook.proc("payer", HIDDEN).load("probe-damaged", (None if st["proof"][0] < 0 else st["proof"][0],
                                                       st["proof"][1], bytes(raw)),
                                     st["proof"][1][:8], st["proof"][1][8:16], st["m"])
        refused = False
    except PqError:
        refused = True
    t("damaged saved proof: the process refuses to hold it", refused)

    chainhook.DISK.clear()
    restart_payer(a)
    c3 = pays(a, b, 3, 4000)
    t("no store: 3 payments accepted", all(c is not None for c in c3) and getattr(a, "accept_error", None) is None)
    t("no store: the first ends the chain openly (claim 0, x 1)",
      c3[0].body["pq"]["c"] == 0 and c3[0].body["pq"].get("x") == 1)
    t("no store: the end is recorded where checkers read it", a.account in chainhook.ENDS)
    t("no store: every payment checks at a checker", all(hook.check(P, c) is None for c in c3))
    chainhook.close_all()
    hook.close_all()
    print(f"{ok} of {ok + len(fails)} passed" + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    return 0 if not fails else 1

if __name__ == "__main__":
    sys.exit(main())
