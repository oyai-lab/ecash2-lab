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
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

TOP = 2_800_000_000

LAB_SETTING = dict(wire_cap_86=False, wire_cap_stakes=False, tier_pools=False)

def lab(rec, lag=4, seed=7):
    P = default_params(pq_step_proof=True, recursive_proof=rec, recursive_lag=lag, **LAB_SETTING)
    if rec:
        chainhook.warm()
    L = Lab(P, seats=SEATS, seed=seed, stake=10**12)
    a, b = L.open_account(f"a{seed}", 3 * TOP), L.open_account(f"b{seed}", 0)
    return P, L, a, b

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5

    P, L, a, b = lab(False)
    c = a.pay([{"payee": b.account, "amount": 1000}])
    t("off: the body carries a step statement and no chain claim", "pq" in c.body and "c" not in c.body["pq"])
    t("off: the chain hook never ran", chainhook.STATS["steps"] == 0 and chainhook.STATS["checked"] == 0)
    cx = copy.deepcopy(c)
    cx.body["pq"]["c"] = 0
    hook.PROOFS[cx.digest()] = hook.PROOFS[c.digest()]
    why = hook.check(P, cx)
    t("off: a chain claim is refused", why is not None and "recursive_proof" in why)

    cb = a.pay([{"payee": b.account, "amount": TOP}])
    t("off (s41): a payment of $2,800 is inside the leaf and carries a step statement",
      getattr(a, "accept_error", None) is None and "pq" in cb.body and hook.check(P, cb) is None)
    cbx = copy.deepcopy(cb.body)
    cbx["outputs"][0]["amount"] = TOP + 1
    t("off (D16): above the banknote cap the leaf keeps its old scope, as before",
      hook.scope_why(P, cbx) is not None)

    P, L, a, b = lab(True, lag=0, seed=11)
    certs = [a.pay([{"payee": b.account, "amount": 1000 + i}]) for i in range(n)]
    acct = a.account
    t("on: every payment accepted", all(getattr(a, "accept_error", None) is None for _ in certs))
    t("on: every body claims the chain to its old head (lag 0)",
      all(cc.body["pq"].get("c") == cc.body["old_head"]["index"] for cc in certs))
    op = certs[0].prev
    t("on: the opening is proven and claims none (no head before it)",
      op is not None and op.body["pq"].get("c") == 0 and op.body["old_head"].get("genesis") is True)
    t("on: the seed digest is the opening's d_old", chainhook.SEEDS.get(acct) == tuple(op.body["pq"]["s"][:8]))
    t("on: the payer stepped the chain once a payment", chainhook.STATS["steps"] >= n)
    t("on: checkers checked chain proofs, none refused", chainhook.STATS["checked"] >= n and chainhook.STATS["refused"] == 0)
    last = certs[-1]
    m = last.body["pq"]["c"]
    t("on: a checker passes the last payment (step and chain)", hook.check(P, last) is None)
    t("on: the chain to m ends at the d_old of the last payment's step (they meet)",
      chainhook.HEADS[(acct, m)] == tuple(last.body["pq"]["s"][:8]))

    def ch(cert):
        return chainhook.check(P, cert)
    good = chainhook.CHAINS[(acct, m)]
    bad = bytearray(good.proof)
    bad[len(bad) // 3] ^= 1
    chainhook.CHAINS[(acct, m)] = chainhook.ChainProofCls(good.stage, good.statement, bytes(bad))
    t("refused: one flipped byte in the chain proof", ch(last) is not None)
    chainhook.CHAINS[(acct, m)] = chainhook.CHAINS[(acct, m - 1)]
    t("refused: an earlier head's chain offered for this head", ch(last) is not None)
    chainhook.CHAINS[(acct, m)] = good
    seed = chainhook.SEEDS[acct]
    chainhook.SEEDS[acct] = tuple((x + 1) % hook.P_KB for x in seed)
    t("refused: a wrong seed digest", ch(last) is not None)
    chainhook.SEEDS[acct] = seed
    hd = chainhook.HEADS[(acct, m)]
    chainhook.HEADS[(acct, m)] = tuple((x + 1) % hook.P_KB for x in hd)
    t("refused: a forged head digest (the chain does not end at the certified head)", ch(last) is not None)
    chainhook.HEADS[(acct, m)] = hd
    del chainhook.CHAINS[(acct, m)]
    t("refused: no chain proof to the claimed head", ch(last) is not None)
    chainhook.CHAINS[(acct, m)] = good
    t("the honest payment checks again", ch(last) is None)

    a2 = L.open_account("other", 50_000_000)
    for i in range(m):
        a2.pay([{"payee": b.account, "amount": 700 + i}])
    other = chainhook.CHAINS.get((a2.account, m))
    if other is not None:
        chainhook.CHAINS[(acct, m)] = other
        t("refused: another account's chain proof at the same count", ch(last) is not None)
        chainhook.CHAINS[(acct, m)] = good
    else:
        t("another account's chain proof at the same count exists", False)
    for name, c_new in (("dropped (0)", 0), ("gone back", m - 1), ("past the old head", m + 1)):
        cc = copy.deepcopy(last)
        cc.body["pq"]["c"] = c_new
        t(f"refused: a chain claim {name}", ch(cc) is not None)
    cc = copy.deepcopy(last)
    cc.prev.body["pq"]["c"] = m - 1
    cc.body["pq"]["c"] = m - 1
    why = ch(cc)
    t("refused: a chain claim lagging past the lag (lag 0)", why is not None and "lag" in why)
    cc = copy.deepcopy(last)
    del cc.body["pq"]["c"]
    hook.PROOFS[cc.digest()] = hook.PROOFS[last.digest()]
    why = hook.check(P, cc)
    t("refused: a body with the chain claim taken out", why is not None and "recursive_proof" in why)

    bx = copy.deepcopy(certs[-1].body)
    bx["outputs"][0]["amount"] = TOP + 1
    t("D16: with the chain on, an output above the banknote cap is inside the wide leaf", hook.scope_why(P, bx) is None)
    big = a.pay([{"payee": b.account, "amount": TOP}])
    t("D16: a payment at the banknote cap ($2,800) is accepted with a step proof and a chain claim",
      getattr(a, "accept_error", None) is None and "pq" in big.body and big.body["pq"].get("c") == big.body["old_head"]["index"])
    after = a.pay([{"payee": b.account, "amount": 304}])
    t("D16: the payment after it claims the chain through it (lag 0) and checks",
      getattr(a, "accept_error", None) is None and after.body["pq"].get("c") == after.body["old_head"]["index"]
      and hook.check(P, after) is None)
    huge = copy.deepcopy(big)
    huge.body["outputs"][0]["amount"] = 1 << 63
    t("D16: an output at 2**63 is outside the wide leaf", hook.scope_why(P, huge.body) is not None)

    out = a.pay([{"payee": b.account, "amount": 300}, {"payee": b.account, "amount": 301}])
    t("liveness: a payment outside the leaf is accepted", getattr(a, "accept_error", None) is None)
    t("D16b: the end is recorded where checkers read it (head and reason)",
      acct in chainhook.ENDS and chainhook.ENDS[acct][1] is not None and "output" in chainhook.ENDS[acct][1])
    cz = a.pay([{"payee": b.account, "amount": 302}])
    t("liveness: after it the account pays on, claiming no chain (section 56: ended openly, x 1)",
      getattr(a, "accept_error", None) is None and cz.body["pq"].get("c") == 0 and cz.body["pq"].get("x") == 1)
    cz2 = a.pay([{"payee": b.account, "amount": 303}])
    t("liveness: and the payment after that too", getattr(a, "accept_error", None) is None and "pq" in cz2.body
      and cz2.body["pq"].get("c") == 0 and hook.check(P, cz2) is None)
    cf = copy.deepcopy(cz2)
    mm = max(k[1] for k in chainhook.CHAINS if k[0] == acct)
    cf.body["pq"]["c"] = mm
    with_x = chainhook.check(P, cf)
    cf.body["pq"].pop("x", None)
    t("D16b: a chain claim beside the open end's x is refused", with_x is not None)
    why = chainhook.check(P, cf)
    t("D16b: a chain claim after the end is refused (it would vouch across the gap)",
      why is not None and ("D16b" in why or "D55b" in why))

    ends_kept = chainhook.ENDS.pop(acct, None)
    try:
        why2 = chainhook.check(P, cf)
        t("D55b: dropping x after a predecessor with x is refused with no end recorded",
          why2 is not None and "D55b" in why2)
        cg = copy.deepcopy(cz)
        cg.prev = out
        cg.body["pq"].pop("x", None)
        cg.body["pq"]["c"] = mm
        why3 = chainhook.check(P, cg)
        t("D55b: a claim above 0 right after a body outside the leaf is refused with no end recorded",
          why3 is not None and "D55b" in why3)
        t("D55b: the honest bodies still check with no end recorded",
          chainhook.check(P, cz) is None and chainhook.check(P, cz2) is None)
    finally:
        if ends_kept is not None:
            chainhook.ENDS[acct] = ends_kept

    times = {}
    for rec in (False, True):
        P, L, a, b = lab(rec, lag=4, seed=21 + rec)
        a.pay([{"payee": b.account, "amount": 999}])
        if rec:
            k0 = {x: len(chainhook.STATS[x]) for x in ("step_s", "check_s", "waited_s")}
        ts = []
        for i in range(n):
            t0 = time.monotonic()
            a.pay([{"payee": b.account, "amount": 900 + i}])
            ts.append(time.monotonic() - t0)
        times[rec] = ts
        t(f"timing run {'on' if rec else 'off'}: all accepted", getattr(a, "accept_error", None) is None)
    off, on = statistics.median(times[False]), statistics.median(times[True])
    st, ck, wt = (chainhook.STATS[x][k0[x]:] or [0.0] for x in ("step_s", "check_s", "waited_s"))

    print(f"MEASURED timing run, after warm-up: {len(ck) / n:.1f} chain checks a payment (one per checker; the lab runs "
          f"them one after another), check median {1000 * statistics.median(ck):.1f} ms (max {1000 * max(ck):.1f}), "
          f"all checks {sum(ck) / n:.2f} s a payment; chain step median {statistics.median(st):.2f} s "
          f"(max {max(st):.2f}); payer waited max {max(wt or [0]):.2f} s", flush=True)
    print(f"MEASURED seats={SEATS} q={os.environ.get('ECASH2_CHAIN_Q', 'default')} payments={n}: "
          f"pay median step-only {off:.2f} s, step+chain {on:.2f} s, ratio {on / off:.3f}; "
          f"chain step {min(chainhook.STATS['step_s']):.2f} to {max(chainhook.STATS['step_s']):.2f} s; "
          f"chain check {1000 * min(chainhook.STATS['check_s']):.1f} to {1000 * max(chainhook.STATS['check_s']):.1f} ms; "
          f"payer waited max {max(chainhook.STATS['waited_s'] or [0]):.2f} s", flush=True)
    sizes = [len(c.proof) for c in chainhook.CHAINS.values()]
    print(f"MEASURED chain proof bytes {min(sizes)} to {max(sizes)}", flush=True)
    print(f"{ok} of {ok + len(fails)} passed" + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    chainhook.close_all()
    hook.close_all()
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
