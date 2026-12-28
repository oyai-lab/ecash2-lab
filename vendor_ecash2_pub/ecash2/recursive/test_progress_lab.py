import copy
import os
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import chainhook, hook

SEATS = int(os.environ.get("LAB_SEATS", "400"))
DELAY = float(os.environ.get("ECASH2_TEST_STEP_DELAY", "15"))
E = 2
LAB_SETTING = dict(wire_cap_86=False, wire_cap_stakes=False, tier_pools=False)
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

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def lab(progress, seed):
    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None, recursive_progress=progress,
                       **LAB_SETTING)
    chainhook.warm(P)
    L = Lab(P, seats=SEATS, seed=seed, stake=10**12)
    a, b = L.open_account(f"a{seed}", 20_000_000), L.open_account(f"b{seed}", 0)
    return P, L, a, b

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    P, L, a, b = lab(E, 61)
    w0 = len(chainhook.STATS["waited_s"])
    certs = [a.pay([{"payee": b.account, "amount": 1000 + i}]) for i in range(n)]
    t("rule on: every payment accepted", getattr(a, "accept_error", None) is None and all(c is not None for c in certs))
    t("rule on: every body carries its claim epoch", all(type(c.body["pq"].get("ce")) is int for c in certs))
    t("rule on: every payment checks at a checker", all(hook.check(P, c) is None for c in certs))
    waits = chainhook.STATS["waited_s"][w0:]
    t("rule on: within an epoch no payer waited", len(waits) >= n and max(waits) < 0.01)
    claims = [(c.body["old_head"]["index"], c.body["pq"]["c"], c.body["pq"]["ce"], c.body["new_head"]["epoch"]) for c in certs]
    print(f"(old head, claim, claim epoch, epoch): {claims}", flush=True)
    t("rule on: the chain trailed the head", any(m < o for o, m, _ce, _e in claims))
    last = certs[-1]

    qq = a.__dict__["_rc_q"]
    with qq.cv:
        standing, pend = qq.m, qq.pending
    print(f"chain at head {standing}, {pend} steps queued", flush=True)
    L.tick(E + 1)
    w0 = len(chainhook.STATS["waited_s"])
    t0 = time.monotonic()
    late = a.pay([{"payee": b.account, "amount": 555}])
    dt = time.monotonic() - t0
    w = chainhook.STATS["waited_s"][w0:]
    lm, lce, le = late.body["pq"]["c"], late.body["pq"]["ce"], late.body["new_head"]["epoch"]
    print(f"after {E + 1} epochs: claim {lm} (last {last.body['pq']['c']}), claim epoch {lce}, epoch {le}, "
          f"payer waited {max(w or [0]):.2f} s, payment {dt:.2f} s (MEASURED)", flush=True)
    t("after E epochs standing: accepted", getattr(a, "accept_error", None) is None and late is not None)
    stood = lm == last.body["pq"]["c"] and lm < late.body["old_head"]["index"]
    t("after E epochs standing: the claim rose (or reached the head), its epoch is the payment's",
      (not stood) and lce == le)
    t("after E epochs standing: the payment checks", hook.check(P, late) is None)
    t("after E epochs standing: the payer waited only if its chain had not risen meanwhile",
      (standing > last.body["pq"]["c"]) or (pend == 0) or max(w or [0]) > 0.1)

    cc = copy.deepcopy(late)
    cc.body["pq"]["c"] = late.prev.body["pq"]["c"]
    cc.body["pq"]["ce"] = late.prev.body["pq"]["ce"]
    why = chainhook.check(P, cc)
    t("refused: the same payment with its claim left standing past E epochs",
      why is not None and ("recursive_progress" in why) and cc.body["pq"]["c"] < cc.body["old_head"]["index"])
    chainhook.close_all()

    P0, L0, a0, b0 = lab(None, 62)
    w0 = len(chainhook.STATS["waited_s"])
    c0 = [a0.pay([{"payee": b0.account, "amount": 1000 + i}]) for i in range(3)]
    L0.tick(E + 1)
    c0.append(a0.pay([{"payee": b0.account, "amount": 555}]))
    t("rule off: all accepted, no claim epoch, no wait", getattr(a0, "accept_error", None) is None
      and all("ce" not in c.body["pq"] for c in c0) and max(chainhook.STATS["waited_s"][w0:]) < 0.01
      and all(hook.check(P0, c) is None for c in c0))
    chainhook.close_all()
    print(f"{ok} of {ok + len(fails)} passed" + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    hook.close_all()
    return 0 if not fails else 1

if __name__ == "__main__":
    sys.exit(main())
