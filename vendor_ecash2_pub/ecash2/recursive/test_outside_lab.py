import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import chainhook, hook

SEATS = int(os.environ.get("LAB_SEATS", "400"))
LAB_SETTING = dict(wire_cap_86=False, wire_cap_stakes=False, tier_pools=False)
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def main():
    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None, **LAB_SETTING)
    chainhook.warm(P)
    L = Lab(P, seats=SEATS, seed=73, stake=10**12)
    a, b = L.open_account("a73", 20_000_000), L.open_account("b73", 0)
    c1 = [a.pay([{"payee": b.account, "amount": 1000 + i}]) for i in range(3)]
    t("before: 3 payments accepted", all(c is not None for c in c1) and getattr(a, "accept_error", None) is None)
    chainhook._queue(a).wait_for(c1[-1].body["old_head"]["index"], timeout=600)
    out = a.pay([{"payee": b.account, "amount": 300}, {"payee": b.account, "amount": 301}])
    t("a payment outside the leaf (two outputs) is accepted",
      out is not None and getattr(a, "accept_error", None) is None and "pq" not in out.body)
    t("its end is recorded where checkers read it", a.account in chainhook.ENDS)
    c2 = [a.pay([{"payee": b.account, "amount": 2000 + i}]) for i in range(3)]
    t("after it: 3 payments accepted", all(c is not None for c in c2) and getattr(a, "accept_error", None) is None)
    t("after it: each ends openly (claim 0, x 1)",
      all(c is not None and c.body["pq"].get("c") == 0 and c.body["pq"].get("x") == 1 for c in c2))
    t("after it: each checks at a checker", all(c is not None and hook.check(P, c) is None for c in c2))
    chainhook.close_all()
    hook.close_all()
    print(f"{ok} of {ok + len(fails)} passed" + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    return 0 if not fails else 1

if __name__ == "__main__":
    sys.exit(main())
