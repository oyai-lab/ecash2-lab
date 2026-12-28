import copy
import os
import sys
import types

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Lab, default_params
from ecash2.recursive import hook, level

SEATS = int(os.environ.get("LAB_SEATS", "400"))
TOP = 2_800_000_000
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

def part(rec: bool, seed: int):
    tag = "chain" if rec else "proven"
    P = default_params(pq_step_proof=True, recursive_proof=rec, account_level=True, recursive_lag=0 if rec else 4)
    if rec:
        from ecash2.recursive import chainhook
        chainhook.warm()
    L = Lab(P, seats=SEATS, seed=seed, stake=10**12)
    a = L.open_account(f"a{seed}", 3 * TOP)
    b = L.open_account(f"b{seed}", 0)
    c = L.open_account(f"c{seed}", 3 * TOP, level=0)
    d = L.open_account(f"d{seed}", 0, level=0)
    R = level.proven_rank(P)
    t(f"{tag}: the first payment sets the level (proven {R}, classical 0)",
      [level.LEVELS.get(w.account) for w in (a, b, c, d)] == [R, R, 0, 0])
    t(f"{tag}: a proven account's opening carries the step part, a classical one's none",
      "pq" in a.last.body and "pq" not in c.last.body if a.last is not None and c.last is not None else False)

    cc = c.pay([{"payee": d.account, "amount": 1000}])
    t(f"{tag}: classical to classical is accepted, no step part", accepted(c) and "pq" not in cc.body)
    ca = a.pay([{"payee": b.account, "amount": 1000}])
    t(f"{tag}: proven to proven is accepted, with the step part", accepted(a) and "pq" in ca.body)
    if rec:
        t(f"{tag}: the proven payment claims the chain to its old head (lag 0)",
          ca.body["pq"].get("c") == ca.body["old_head"]["index"])
    cb = c.pay([{"payee": b.account, "amount": 2000}])
    t(f"{tag}: classical money paid to a proven account is accepted (lower into higher)", accepted(c))
    fb = b.pay([], [L.credit(cb, 0), L.credit(ca, 0)])
    t(f"{tag}: the proven account folds classical and proven credits", accepted(b) and "pq" in fb.body)

    fq = d.build([], [L.credit(cc, 0)])

    why = None
    try:
        a.build([{"payee": d.account, "amount": 500}], [])
    except Exception as x:
        why = getattr(x, "why", str(x))
    t(f"{tag}: refused by the payer's wallet: a proven account pays a classical one", lv(why))
    keep = level.STATED.pop(d.account)
    rq = a.build([{"payee": d.account, "amount": 500}], [])
    level.STATED[d.account] = keep
    t(f"{tag}: a body past the wallet passes the checkers' level rule (they do not see the payee)",
      level.check(P, rq) is None)
    t(f"{tag}: refused: the classical payee folds that output",
      lv(level.check(P, ns(fq.body, [L.credit(rq, 0)], prev=fq.prev))))

    t(f"{tag}: control: the classical account folds a classical credit", hook.check(P, fq) is None)
    t(f"{tag}: refused: a classical account folds a proven account's credit",
      lv(level.check(P, ns(fq.body, [L.credit(ca, 0)], prev=fq.prev))))

    e = L.open_account(f"e{seed}", 0, level=0)
    op = e.last
    t(f"{tag}: refused: a proven credit folded at a classical first payment",
      op is not None and lv(level.check(P, ns(op.body, [L.credit(ca, 0)]))))

    why = None
    try:
        a.build([{"payee": b.account, "amount": 300}, {"payee": b.account, "amount": 301}], [])
    except Exception as x:
        why = getattr(x, "why", str(x))
    t(f"{tag}: refused by its own wallet, nothing sent: a proven account's payment outside the leaf (section 48)",
      lv(why))
    level.WALLET_GUARD = False
    two = a.build([{"payee": b.account, "amount": 300}, {"payee": b.account, "amount": 301}], [])
    level.WALLET_GUARD = True
    t(f"{tag}: the two-output body is outside the leaf", hook.scope_why(P, two.body) is not None)
    t(f"{tag}: refused: a proven account pays outside the leaf",
      lv(hook.check(P, two)))
    one = a.build([{"payee": b.account, "amount": 302}], [])
    bx = copy.deepcopy(one.body)
    bx.pop("pq", None)
    t(f"{tag}: refused: a proven account's body with the step part taken out",
      lv(level.check(P, ns(bx, prev=one.prev))))

    t(f"{tag}: refused: a later body shown without its predecessor", level.check(P, ns(one.body)) is not None
      and "predecessor" in level.check(P, ns(one.body)))
    px = copy.deepcopy(one.prev.body)
    px.pop("pq", None)
    from ecash2.core import Certificate, cert_valid
    fake = Certificate(px, one.prev.sigs, one.prev.skips, None, None, one.prev.accept, one.prev.owner,
                       one.prev.releases)
    t(f"{tag}: a predecessor with its step part taken out reads classical, so the body is refused",
      lv(level.check(P, ns(one.body, prev=fake))))
    t(f"{tag}: and that altered predecessor fails the core's predecessor check",
      cert_valid(P, L.roster, Certificate(one.body, one.sigs, one.skips, fake, one.folds, one.accept, one.owner,
                                          one.releases)) is not None)
    cu = c.build([{"payee": d.account, "amount": 6}], [])
    cux = copy.deepcopy(cu.body)
    cux["pq"] = copy.deepcopy(one.body["pq"])
    t(f"{tag}: refused: a classical account's body carrying the step part",
      lv(level.check(P, ns(cux, prev=cu.prev))))
    saved = dict(level.STATED)
    level.STATED.clear()
    same = [level.check(P, ns(bx, prev=one.prev)) is not None, level.check(P, one) is None,
            level.check(P, cu) is None, level.check(P, ns(fq.body, [L.credit(ca, 0)], prev=fq.prev)) is not None]
    level.STATED.update(saved)
    t(f"{tag}: with the lab directory emptied, every checker result is unchanged (no table)", all(same))
    cq = c.build([{"payee": d.account, "amount": 7}], [])
    t(f"{tag}: control: a classical account's body in the leaf without the step part passes",
      "pq" not in cq.body and hook.check(P, cq) is None)

    c2 = c.pay([{"payee": d.account, "amount": 8}])
    a2 = a.pay([{"payee": b.account, "amount": 9}])
    t(f"{tag}: payments go on and the levels stay as set",
      accepted(c) and accepted(a) and "pq" not in c2.body and "pq" in a2.body
      and [level.LEVELS.get(w.account) for w in (a, b, c, d)] == [R, R, 0, 0])
    if rec:
        t(f"{tag}: the proven account's later payment still claims the chain (no end recorded)",
          a2.body["pq"].get("c") == a2.body["old_head"]["index"])

    why = None
    try:
        a.pay([{"payee": d.account, "amount": 11}])
        why = getattr(a, "accept_error", None)
    except Exception as x:
        why = getattr(x, "why", str(x))
    t(f"{tag}: end to end: proven money sent to a classical account is refused before it is sent", lv(why))
    return P

def main():

    P0 = default_params(pq_step_proof=True)
    L0 = Lab(P0, seats=SEATS, seed=3, stake=10**12)
    n0 = len(level.LEVELS)
    x = L0.open_account("x3", 3 * TOP, level=0)
    y = L0.open_account("y3", 0, level=0)
    cx = x.pay([{"payee": y.account, "amount": 100}])
    t("off: an account opened with level=0 still carries the step part; no level is kept",
      accepted(x) and "pq" in cx.body and len(level.LEVELS) == n0 and level.STATS["refused"] == 0)
    two = x.build([{"payee": y.account, "amount": 1}, {"payee": y.account, "amount": 2}], [])
    t("off: a body outside the leaf passes the hook as before", hook.check(P0, two) is None)
    try:
        default_params(account_level=True)
        t("Params: account_level without pq_step_proof is refused", False)
    except ValueError:
        t("Params: account_level without pq_step_proof is refused", True)
    part(False, 5)
    if "chain" in sys.argv[1:]:
        part(True, 9)
    print(f"{ok} of {ok + len(fails)}" + (f"; FAILED: {fails}" if fails else ""), flush=True)
    os._exit(0 if not fails else 1)

if __name__ == "__main__":
    main()
