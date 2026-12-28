import copy
import os
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import hiddenform as hf
from ecash2.recursive import hook

SEATS = int(os.environ.get("LAB_SEATS", "400"))
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def lab(on):
    P = default_params(hidden_amounts=True, pq_step_proof=on, pq_hidden_form=on)
    L = Lab(P, seats=SEATS, seed=7, stake=10**12)
    a, b = L.open_account("a", 500_000_000), L.open_account("b", 0)
    return P, L, a, b

def main():
    t0 = time.time()
    P, L, a, b = lab(False)
    c = a.pay([{"payee": b.account, "amount": 20_000_000}])
    t("off: a hidden body carries no step part", "pq" not in c.body)
    t("off: the hook never ran", hook.STATS["stated"] == 0 and hook.STATS["checked"] == 0)

    P, L, a, b = lab(True)
    st0, ch0 = hook.STATS["stated"], hook.STATS["checked"]
    c1 = a.pay([{"payee": b.account, "amount": 20_000_000}])
    op = c1.prev
    t("on: the opening carries a hidden part (wire fold from the seed head)",
      op is not None and hf.shape_ok(op.body.get("pq")) and op.body["old_head"].get("genesis") is True
      and op.body["pq"].get("o") and op.body["pq"]["o"][0] is not None)
    t("on: the payment carries a hidden part and is accepted",
      hf.shape_ok(c1.body.get("pq")) and getattr(a, "accept_error", None) is None and hook.STATS["refused"] == 0)
    t("on: its step starts at the opening's d_new", list(c1.body["pq"]["s"][:8]) == list(op.body["pq"]["s"][8:16]))
    t("on: checkers checked the step proofs", hook.STATS["checked"] - ch0 >= P.u and hook.STATS["stated"] > st0)
    q = c1.body["pq"]
    flat = repr(q)
    t("on: no amount, balance or Pedersen blinder in the part", "20000000" not in flat and set(q) <= {"s", "h", "m", "e", "o"}
      and q["m"] == 0)
    t("checker passes the honest payment", hook.check(P, c1) is None)

    def refused(cert):
        return hook.check(P, cert) is not None
    good = hook.PROOFS[c1.digest()]
    hook.PROOFS.pop(c1.digest())
    t("refused: no proof with the request", refused(c1))
    hook.PROOFS[c1.digest()] = hook.PROOFS[op.digest()]
    t("refused: the proof of another payment", refused(c1))
    hook.PROOFS[c1.digest()] = good
    for name, edit in (("the part removed", lambda b_: b_.pop("pq")),
                       ("m above 2", lambda b_: b_["pq"].__setitem__("m", 3)),
                       ("the fee", lambda b_: b_.__setitem__("fee", b_["fee"] + 1)),
                       ("the output note", lambda b_: b_["pq"]["h"]["out"].__setitem__(0, (b_["pq"]["h"]["out"][0] + 1) % hook.P_KB)),
                       ("the balance commitment (hash)", lambda b_: b_["pq"]["h"]["bal_c"].__setitem__(0, 5)),
                       ("an empty slot's blinder", lambda b_: b_["pq"]["e"].__setitem__(0, [1] * 8))):
        cx = copy.deepcopy(c1)
        edit(cx.body)
        hook.PROOFS[cx.digest()] = good
        t(f"refused: {name}", refused(cx))
    cx = copy.deepcopy(c1)
    cx.prev.body["pq"]["s"][8] = (cx.prev.body["pq"]["s"][8] + 1) % hook.P_KB
    t("refused: the step does not start at its predecessor's d_new", refused(cx))

    cb = b.pay([{"payee": a.account, "amount": 15_000_000}], [L.credit(c1, 0)])
    t("fold: the payee's body carries a hidden part with m = 1, accepted",
      hf.shape_ok(cb.body.get("pq")) and cb.body["pq"]["m"] == 1 and getattr(b, "accept_error", None) is None)
    t("fold: the fold note is the payer's output note (D7)", cb.body["pq"]["h"]["folds"][0] == c1.body["pq"]["h"]["out"])
    cx = copy.deepcopy(cb)
    cx.body["pq"]["h"]["folds"][0] = list(op.body["pq"]["h"]["out"])
    hook.PROOFS[cx.digest()] = hook.PROOFS[cb.digest()]
    t("refused: a fold note that is not the credited note", refused(cx))
    with hook._lock:
        kept = dict(hook.SPENT_TAGS)
    cy = copy.deepcopy(cb)
    cy.body["old_head"] = dict(cy.body["old_head"])
    tag = tuple(cb.body["pq"]["h"]["tags"][0])
    with hook._lock:
        hook.SPENT_TAGS[tag] = tuple([7] * 8)
    hook.PROOFS[cy.digest()] = hook.PROOFS[cb.digest()]
    t("refused: one credit folded twice (its tag kept by another head)", refused(cy))
    with hook._lock:
        hook.SPENT_TAGS.clear()
        hook.SPENT_TAGS.update(kept)
    print(f"test_hidden_hook: {ok} of {ok + len(fails)} passed in {time.time() - t0:.0f} s")
    hook.close_all()
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
