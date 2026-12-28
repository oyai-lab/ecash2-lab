import copy
import os
import statistics
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import chainhook, hook

SEATS = int(os.environ.get("LAB_SEATS", "400"))
HIDDEN = os.environ.get("ECASH2_TEST_HIDDEN", "") == "1"
DELAY = float(os.environ.get("ECASH2_TEST_STEP_DELAY", "0" if HIDDEN else "15"))
_orig_proc = chainhook.proc

class _Slow:
    def __init__(self, p):
        self.p = p

    def __getattr__(self, k):
        return getattr(self.p, k)

    def next(self, *a):
        time.sleep(DELAY)
        return self.p.next(*a)

chainhook.proc = lambda role, hidden=False: (_Slow(_orig_proc(role, hidden)) if role == "payer"
                                             else _orig_proc(role, hidden))
ok, fails = 0, []
TOP = 2_800_000_000

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

LAB_SETTING = dict(wire_cap_86=False, wire_cap_stakes=False, tier_pools=False)

def lab(rec, lag, seed):
    hx = dict(hidden_amounts=True, pq_hidden_form=True) if HIDDEN else {}
    P = default_params(pq_step_proof=True, recursive_proof=rec, recursive_lag=lag, **hx, **LAB_SETTING)
    if rec:
        chainhook.warm(P)
    L = Lab(P, seats=SEATS, seed=seed, stake=10**12)
    a, b = L.open_account(f"a{seed}", 500_000_000), L.open_account(f"b{seed}", 0)
    return P, L, a, b

def drain(a, timeout=900):
    qq = a.__dict__.get("_rc_q")
    if qq is None:
        return
    with qq.cv:
        qq.cv.wait_for(lambda: qq.pending == 0, timeout)

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t("Params: recursive_lag None is allowed", default_params(pq_step_proof=True, recursive_proof=True,
                                                               recursive_lag=None).recursive_lag is None)
    try:
        default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=-1)
        t("Params: a negative lag is refused", False)
    except ValueError:
        t("Params: a negative lag is refused", True)

    P, L, a, b = lab(True, None, 41)
    w0 = len(chainhook.STATS["waited_s"])
    certs = [a.pay([{"payee": b.account, "amount": 1000 + i}]) for i in range(n)]
    acct = a.account
    t("no bound: every payment accepted", getattr(a, "accept_error", None) is None and all(c is not None for c in certs))
    waits = chainhook.STATS["waited_s"][w0:]
    t("no bound: no payment waited for the chain", len(waits) >= n and max(waits) < 0.01)
    claims = [c.body["pq"]["c"] for c in certs]
    olds = [c.body["old_head"]["index"] for c in certs]
    print(f"claims {claims} at old heads {olds}", flush=True)
    t("no bound: the claims never go back", all(x <= y for x, y in zip(claims, claims[1:])))
    t("no bound: no claim passes its old head", all(0 <= m <= o for m, o in zip(claims, olds)))
    t("no bound: the chain trailed the head (payments outran the steps)", any(m < o for m, o in zip(claims, olds)))
    t("no bound: every payment checks at a checker", all(hook.check(P, c) is None for c in certs))
    drain(a)
    caught = a.pay([{"payee": b.account, "amount": 777}])
    t("no bound: after a pause the chain has caught up, the claim reaches the old head",
      getattr(a, "accept_error", None) is None and caught.body["pq"]["c"] == caught.body["old_head"]["index"]
      and hook.check(P, caught) is None)

    last = caught
    m = last.body["pq"]["c"]

    def ch(cert, PP=P):
        return chainhook.check(PP, cert)
    for name, c_new in (("gone back", last.prev.body["pq"]["c"] - 1), ("past the old head", last.body["old_head"]["index"] + 1),
                        ("malformed (-1)", -1), ("malformed (text)", "3")):
        cc = copy.deepcopy(last)
        cc.body["pq"]["c"] = c_new
        t(f"refused: a chain claim {name}", ch(cc) is not None)
    good = chainhook.CHAINS[(acct, m)]
    bad = bytearray(good.proof)
    bad[len(bad) // 2] ^= 1
    chainhook.CHAINS[(acct, m)] = chainhook.ChainProofCls(good.stage, good.statement, bytes(bad))
    t("refused: one flipped byte in the chain proof", ch(last) is not None)
    chainhook.CHAINS[(acct, m)] = chainhook.CHAINS[(acct, m - 1)]
    t("refused: an earlier head's chain offered for this head", ch(last) is not None)
    chainhook.CHAINS[(acct, m)] = good
    t("the honest payment checks again", ch(last) is None)
    cc = copy.deepcopy(last)
    del cc.body["pq"]["c"]
    hook.PROOFS[cc.digest()] = hook.PROOFS[last.digest()]
    why = hook.check(P, cc)
    t("refused: a body with the chain claim taken out", why is not None and "recursive_proof" in why)

    cc = copy.deepcopy(last)
    cc.prev.body["pq"]["c"] = 1
    cc.body["pq"]["c"] = 1
    t("no bound: a claim far behind the head, not going back, checks", ch(cc) is None)
    P0 = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=0)
    why = ch(cc, P0)
    t("lag 0: the same body is refused for lagging", why is not None and "lag" in why)

    first = certs[0]
    cc = copy.deepcopy(first)
    cc.body["pq"]["c"] = 0
    t("no bound: the payment after the opening may claim none", ch(cc) is None)
    t("lag 0: there it must claim at least head 1", ch(cc, P0) is not None)
    chainhook.close_all()

    times, waited, trail = {}, {}, {}
    for name, rec, lg, sd in (("off", False, 4, 51), ("lag 4", True, 4, 52), ("no bound", True, None, 53)):
        P, L, a, b = lab(rec, lg, sd)
        a.pay([{"payee": b.account, "amount": 999}])
        drain(a)
        w0 = len(chainhook.STATS["waited_s"])
        ts, cs = [], []
        for i in range(n):
            t0 = time.monotonic()
            c = a.pay([{"payee": b.account, "amount": 900 + i}])
            ts.append(time.monotonic() - t0)
            if rec:
                cs.append(c.body["old_head"]["index"] - c.body["pq"]["c"])
        t(f"timing {name}: all accepted", getattr(a, "accept_error", None) is None)
        times[name] = ts
        waited[name] = chainhook.STATS["waited_s"][w0:] if rec else [0.0]
        trail[name] = cs
        drain(a)
        chainhook.close_all()
    off = statistics.median(times["off"])
    for name in ("off", "lag 4", "no bound"):
        md = statistics.median(times[name])
        print(f"MEASURED seats={SEATS} q={os.environ.get('ECASH2_CHAIN_Q', 'default')} back to back n={n} {name}: "
              f"pay median {md:.2f} s (max {max(times[name]):.2f}), ratio to off {md / off:.3f}; "
              f"payer waited max {max(waited[name] or [0]):.2f} s, total {sum(waited[name]):.2f} s; "
              f"chain trails head by {trail[name]}", flush=True)
    st = chainhook.STATS["step_s"]
    print(f"MEASURED chain step with the added {DELAY:.0f} s: {min(st):.2f} to {max(st):.2f} s "
          f"(median {statistics.median(st):.2f}; the opening has no added delay)", flush=True)
    print(f"hidden={HIDDEN} delay={DELAY}", flush=True)
    print(f"{ok} of {ok + len(fails)} passed" + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    hook.close_all()

if __name__ == "__main__":
    main()
