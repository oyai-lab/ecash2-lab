import copy
import os
import statistics
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import chainhook, hook
from ecash2.recursive import hiddenform as hf

SEATS = int(os.environ.get("LAB_SEATS", "400"))
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def lab(rec, lag=0, seed=7):
    P = default_params(hidden_amounts=True, pq_step_proof=True, pq_hidden_form=True, recursive_proof=rec,
                       recursive_lag=lag)
    if rec:
        chainhook.warm(P)
    L = Lab(P, seats=SEATS, seed=seed, stake=10**12)
    a, b = L.open_account(f"a{seed}", 500_000_000), L.open_account(f"b{seed}", 0)
    return P, L, a, b

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    t0 = time.time()

    P, L, a, b = lab(False)
    c = a.pay([{"payee": b.account, "amount": 20_000_000}])
    t("chain off: the hidden part carries no chain claim", hf.shape_ok(c.body.get("pq")) and "c" not in c.body["pq"])
    t("chain off: the chain hook never ran", chainhook.STATS["steps"] == 0 and chainhook.STATS["checked"] == 0)
    cx = copy.deepcopy(c)
    cx.body["pq"]["c"] = 0
    hook.PROOFS[cx.digest()] = hook.PROOFS[c.digest()]
    why = hook.check(P, cx)
    t("chain off: a chain claim on a hidden part is refused", why is not None and "recursive_proof" in why)

    P, L, a, b = lab(True, lag=0, seed=11)
    certs = [a.pay([{"payee": b.account, "amount": 10_000_000 + i}]) for i in range(n)]
    acct = a.account
    t("on: every hidden payment accepted", getattr(a, "accept_error", None) is None
      and all(hf.shape_ok(cc.body.get("pq")) for cc in certs))
    t("on: every body claims the chain to its old head (lag 0)",
      all(cc.body["pq"].get("c") == cc.body["old_head"]["index"] for cc in certs))
    op = certs[0].prev
    t("on: the hidden opening carries the part and claims none",
      op is not None and hf.shape_ok(op.body.get("pq")) and op.body["pq"].get("c") == 0
      and op.body["old_head"].get("genesis") is True)
    t("on: the seed digest is the opening's d_old", chainhook.SEEDS.get(acct) == tuple(op.body["pq"]["s"][:8]))
    t("on: the payer stepped the hiding chain (hchainstep), not the plain one",
      chainhook.STATS["steps"] >= n and chainhook._queue(a).hidden and "hpayer" in chainhook._procs)
    t("on: checkers checked chain proofs, none refused",
      chainhook.STATS["checked"] >= n and chainhook.STATS["refused"] == 0)
    last = certs[-1]
    m = last.body["pq"]["c"]
    flat = repr(last.body["pq"])
    t("on: no amount in the hidden part with the claim", "10000000" not in flat and str(10_000_000 + n - 1) not in flat
      and set(last.body["pq"]) <= {"s", "h", "m", "e", "o", "c"})
    t("on: a checker passes the last payment (hidden step and hiding chain)", hook.check(P, last) is None)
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

    a2 = L.open_account("other", 300_000_000)
    for i in range(m):
        a2.pay([{"payee": b.account, "amount": 10_000_100 + i}])
    other = chainhook.CHAINS.get((a2.account, m))
    t("another hidden account's chain at the same count exists", other is not None)
    if other is not None:
        chainhook.CHAINS[(acct, m)] = other
        t("refused: another hidden account's chain proof at the same count", ch(last) is not None)
        chainhook.CHAINS[(acct, m)] = good

    import hashlib
    nums_seq = [chainhook.NUMS[(acct, i + 1)] for i in range(m)]
    pp = chainhook.proc("payer", False)
    h = "plain-" + hashlib.sha256(acct.encode()).hexdigest()[:16]
    pc = pp.open(h, nums_seq[0])
    for x in nums_seq[1:]:
        pc = pp.next(h, x)
    chainhook.CHAINS[(acct, m)] = pc
    t("refused: a plain (not hiding) chain proof of the same payments", ch(last) is not None)
    chainhook.CHAINS[(acct, m)] = good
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
    t("refused: a hidden part with the chain claim taken out", why is not None and "recursive_proof" in why)

    cb = b.pay([{"payee": a.account, "amount": 10_000_000}], [L.credit(last, 0)])
    t("fold: the payee's hidden body is accepted with m = 1 and a chain claim",
      getattr(b, "accept_error", None) is None and hf.shape_ok(cb.body.get("pq")) and cb.body["pq"]["m"] == 1
      and "c" in cb.body["pq"])
    cb2 = b.pay([{"payee": a.account, "amount": 10_000_001}], [L.credit(certs[0], 0)])
    t("fold: the payee's next payment claims its chain and checks",
      getattr(b, "accept_error", None) is None and cb2.body["pq"].get("c") == cb2.body["old_head"]["index"]
      and hook.check(P, cb2) is None)
    print(f"functional part: {ok} of {ok + len(fails)} in {time.time() - t0:.0f} s", flush=True)

    times = {}
    k0 = {}
    for rec in (False, True):
        P, L, a, b = lab(rec, lag=4, seed=21 + rec)
        a.pay([{"payee": b.account, "amount": 10_000_200}])
        if rec:
            k0 = {x: len(chainhook.STATS[x]) for x in ("step_s", "check_s", "waited_s")}
        ts = []
        for i in range(n):
            s0 = time.monotonic()
            a.pay([{"payee": b.account, "amount": 10_000_300 + i}])
            ts.append(time.monotonic() - s0)
        times[rec] = ts
        t(f"timing run {'on' if rec else 'off'}: all accepted", getattr(a, "accept_error", None) is None)
    off, on = statistics.median(times[False]), statistics.median(times[True])
    st, ck, wt = (chainhook.STATS[x][k0[x]:] or [0.0] for x in ("step_s", "check_s", "waited_s"))
    print(f"MEASURED seats={SEATS} q={os.environ.get('ECASH2_CHAIN_Q', 'default')} payments={n}: pay median hidden "
          f"form {off:.2f} s, with hiding chain {on:.2f} s, ratio {on / off:.3f}; chain step median "
          f"{statistics.median(st):.2f} s (max {max(st):.2f}); chain check median {1000 * statistics.median(ck):.1f} ms "
          f"(max {1000 * max(ck):.1f}), {len(ck) / n:.1f} a payment; payer waited max {max(wt or [0]):.2f} s", flush=True)
    sizes = [len(x.proof) for (ac, _), x in chainhook.CHAINS.items()]
    print(f"MEASURED chain proof bytes {min(sizes)} to {max(sizes)}", flush=True)
    print(f"test_hidden_chain: {ok} of {ok + len(fails)} passed in {time.time() - t0:.0f} s"
          + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    chainhook.close_all()
    hook.close_all()
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
