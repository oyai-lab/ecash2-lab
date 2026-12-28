import copy
import os
import sys
import types

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import hiddenform as hf
from ecash2.recursive import hook, level

SEATS = int(os.environ.get("LAB_SEATS", "400"))
ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

def accepted(w):
    return getattr(w, "accept_error", None) is None

def lv(why):
    return why is not None and "rule" in why

def ns(body, folds=(), prev=None):
    return types.SimpleNamespace(body=body, folds=list(folds), prev=prev)

def main():
    P = default_params(hidden_amounts=True, pq_step_proof=True, pq_hidden_form=True, account_level=True)
    L = Lab(P, seats=SEATS, seed=11, stake=10**12)
    a = L.open_account("ha", 500_000_000)
    b = L.open_account("hb", 0)
    c = L.open_account("hc", 500_000_000, level=0)
    d = L.open_account("hd", 0, level=0)
    t("hidden: every account here is hidden", all(w.hidden for w in (a, b, c, d)))
    t("hidden: a proven opening carries the hidden part; a classical opening none",
      hf.shape_ok(a.last.body.get("pq")) and "pq" not in c.last.body)
    t("hidden: the openings set the levels (proven 1, classical 0), read from their certified bodies",
      [level.body_rank(P, w.last.body) for w in (a, b, c, d)] == [1, 1, 0, 0])

    cd = c.pay([{"payee": d.account, "amount": 20_000_000}])
    t("hidden: classical to classical, end to end, no step part", accepted(c) and "pq" not in cd.body)
    ab = a.pay([{"payee": b.account, "amount": 20_000_000}])
    t("hidden: proven to proven, end to end, with the hidden part", accepted(a) and hf.shape_ok(ab.body.get("pq")))
    cb = c.pay([{"payee": b.account, "amount": 20_000_000}])
    t("hidden: classical money paid to a proven account is accepted", accepted(c))
    why = None
    try:
        b.pay([{"payee": a.account, "amount": 15_000_000}], [L.credit(cb, 0)])
    except Exception as x:
        why = getattr(x, "why", str(x))
    t("hidden: a proven account cannot fold a classical hidden credit (its amount was never in the hash proof); "
      "its own wallet refuses at once, nothing sent (section 48, FOR RULING)", lv(why) and "hidden step part" in why)
    t("hidden: the proven account's head did not move; it still pays", b.last.body["new_head"] == b.head)
    fb = b.pay([{"payee": a.account, "amount": 15_000_000}], [L.credit(ab, 0)])
    t("hidden: the proven account folds a proven credit, with its hidden part",
      accepted(b) and hf.shape_ok(fb.body.get("pq")))
    fd = d.pay([{"payee": c.account, "amount": 15_000_000}], [L.credit(cd, 0)])
    t("hidden: the classical account folds a classical credit, no part", accepted(d) and "pq" not in fd.body)

    why = None
    try:
        a.pay([{"payee": d.account, "amount": 20_000_000}])
        why = getattr(a, "accept_error", None)
    except Exception as x:
        why = getattr(x, "why", str(x))
    t("hidden: refused by the payer's wallet: proven money to a classical account (receipt)", lv(why))
    t("hidden: refused: a classical account folds a proven credit (fold)",
      lv(level.check(P, ns(fd.body, [L.credit(ab, 0)], prev=fd.prev))))
    bx = copy.deepcopy(fb.body)
    bx.pop("pq", None)
    t("hidden: refused: a proven account's hidden body with its part taken out",
      lv(level.check(P, ns(bx, prev=fb.prev))))
    dx = copy.deepcopy(fd.body)
    dx["pq"] = copy.deepcopy(fb.body["pq"])
    t("hidden: refused: a classical account's hidden body carrying a part (no raising the level)",
      lv(level.check(P, ns(dx, prev=fd.prev))))
    saved = dict(level.STATED)
    level.STATED.clear()
    same = [level.check(P, fb) is None, level.check(P, fd) is None,
            level.check(P, ns(bx, prev=fb.prev)) is not None,
            level.check(P, ns(fd.body, [L.credit(ab, 0)], prev=fd.prev)) is not None]
    level.STATED.update(saved)
    t("hidden: with the lab directory emptied, every checker result is unchanged (no table)", all(same))
    c2 = c.pay([{"payee": d.account, "amount": 20_000_000}])
    a2 = a.pay([{"payee": b.account, "amount": 20_000_000}])
    t("hidden: payments go on and the levels stay as set",
      accepted(c) and accepted(a) and "pq" not in c2.body and hf.shape_ok(a2.body.get("pq")))
    print(f"{ok} of {ok + len(fails)}" + (f"; FAILED: {fails}" if fails else ""), flush=True)
    os._exit(0 if not fails else 1)

if __name__ == "__main__":
    main()
