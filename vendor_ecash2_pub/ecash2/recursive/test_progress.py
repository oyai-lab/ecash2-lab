import os
import sys
import threading
import time
import types

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
sys.path.insert(0, ROOT)
from ecash2.core import Params, default_params
from ecash2.recursive import chainhook

ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name, flush=True)

class _Accept:
    def check(self, *a):
        return None

chainhook.proc = lambda role, hidden=False: _Accept()
ACCT = "acct-progress"

def body(old, epoch, c, ce=None):
    pq = {"s": [0] * 17, "c": c}
    if ce is not None:
        pq["ce"] = ce
    return {"old_head": {"account": ACCT, "index": old, "epoch": epoch - 1},
            "new_head": {"account": ACCT, "index": old + 1, "epoch": epoch}, "epoch": epoch, "pq": pq}

def cert(b, prev=None):
    return types.SimpleNamespace(body=b, prev=prev)

def pair(old, epoch, c, ce, p_c, p_ce, p_epoch=None):

    pb = body(old - 1, p_epoch if p_epoch is not None else epoch - 1, p_c, p_ce)
    b = body(old, epoch, c, ce)
    b["old_head"] = dict(pb["new_head"])
    return cert(b, cert(pb))

def main():
    P = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None, recursive_progress=10)
    P0 = default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None)
    t("Params: the rule is off by default", Params().recursive_progress is None and default_params().recursive_progress is None)
    t("Params: 10 epochs allowed", P.recursive_progress == 10)
    for bad in (0, -3, 1.5, "10"):
        try:
            default_params(pq_step_proof=True, recursive_proof=True, recursive_lag=None, recursive_progress=bad)
            t(f"Params: {bad!r} refused", False)
        except ValueError:
            t(f"Params: {bad!r} refused", True)

    chainhook.SEEDS[ACCT] = tuple(range(8))
    for i in range(0, 60):
        chainhook.HEADS[(ACCT, i)] = tuple(range(8))
        chainhook.CHAINS[(ACCT, i)] = object()
    chainhook.ENDS.pop(ACCT, None)
    ch = chainhook.check

    t("passed: the claim rose, its epoch is the payment's", ch(P, pair(20, 100, 12, 100, 11, 95)) is None)
    t("passed: the claim stood, within E epochs", ch(P, pair(20, 100, 11, 90, 11, 90)) is None)
    t("passed: the claim stood exactly E epochs", ch(P, pair(20, 100, 11, 90, 11, 90)) is None)
    t("passed: a claim at the old head, however old its epoch", ch(P, pair(20, 500, 20, 100, 20, 100)) is None)
    t("passed: the first claim (no step predecessor) at the payment's epoch",
      ch(P, cert(body(0, 7, 0, 7))) is None)

    why = ch(P, pair(20, 101, 11, 90, 11, 90))
    t("refused: the claim stood below the old head for more than E epochs", why is not None and "risen" in why)
    why = ch(P, pair(20, 100, 11, 99, 11, 90))
    t("refused: the claim epoch moved without the claim rising", why is not None and "moved" in why)
    why = ch(P, pair(20, 100, 12, 99, 11, 90))
    t("refused: the claim rose with an epoch not the payment's", why is not None and "rose" in why)
    for name, ce in (("missing", None), ("ahead of the payment", 101), ("negative", -1), ("text", "100")):
        c = pair(20, 100, 12, 100, 11, 95)
        if ce is None:
            del c.body["pq"]["ce"]
        else:
            c.body["pq"]["ce"] = ce
        why = ch(P, c)
        t(f"refused: a claim epoch {name}", why is not None and "recursive_progress" in why)
    why = ch(P0, pair(20, 100, 12, 100, 11, 95))
    t("refused: a claim epoch with the rule off", why is not None and "where the rules have none" in why)
    t("rule off: the same body without it passes", ch(P0, pair(20, 100, 12, None, 11, None)) is None)

    chainhook.ENDS[ACCT] = (15, "outside the leaf")
    t("passed: a claim of none after the chain ended, epoch old", ch(P, pair(20, 300, 0, 100, 0, 100)) is None)
    chainhook.ENDS.pop(ACCT)
    why = ch(P, pair(20, 300, 0, 100, 0, 100))
    t("refused: a claim of none standing too long while the chain is owed", why is not None and "risen" in why)

    seq, prev, refused_at = [], None, None
    for k in range(1, 30):
        b = body(k + 3, 100 + k, 3, 101 if k > 1 else 101)
        if prev is not None:
            b["old_head"] = dict(prev.body["new_head"])
        c = cert(b, prev)
        why = ch(P, c)
        if why and refused_at is None:
            refused_at = k
        prev = c
    t("a payer that never steps is refused once E epochs pass (at the 11th epoch after the rise)", refused_at == 12)

    w = types.SimpleNamespace(P=P, account=ACCT)
    qq = chainhook._queue(w)
    with qq.cv:
        qq.active, qq.m, qq.pending = True, 3, 0
    b = body(5, 100, None)
    chainhook.claim(w, b)
    t("payer: a first claim takes the payment's epoch", b["pq"]["c"] == 3 and b["pq"]["ce"] == 100)
    b = body(6, 104, None)
    chainhook.claim(w, b)
    t("payer: a claim that stands keeps its epoch", b["pq"]["c"] == 3 and b["pq"]["ce"] == 100)
    with qq.cv:
        qq.m = 5
    b = body(7, 106, None)
    chainhook.claim(w, b)
    t("payer: a claim that rises takes the payment's epoch", b["pq"]["c"] == 5 and b["pq"]["ce"] == 106)

    with qq.cv:
        qq.pending = 1

    def land():
        time.sleep(0.3)
        with qq.cv:
            qq.m, qq.pending = 6, 0
            qq.cv.notify_all()
    threading.Thread(target=land, daemon=True).start()
    w0 = len(chainhook.STATS["waited_s"])
    b = body(8, 117, None)
    t0 = time.monotonic()
    chainhook.claim(w, b)
    dt = time.monotonic() - t0
    t("payer: a claim standing more than E epochs waits for one head, then rises",
      b["pq"]["c"] == 6 and b["pq"]["ce"] == 117 and 0.2 < dt < 5 and len(chainhook.STATS["waited_s"]) > w0)
    b9 = body(9, 118, None)
    t0 = time.monotonic()
    chainhook.claim(w, b9)
    t("payer: within E epochs it does not wait", time.monotonic() - t0 < 0.05 and b9["pq"]["ce"] == 117)

    chainhook.ENDS.pop(ACCT, None)
    pb = body(8, 117, 6, 117)
    b9["old_head"] = dict(pb["new_head"])
    t("payer's claim passes at the checker", ch(P, cert(b9, cert(pb))) is None)

    w2 = types.SimpleNamespace(P=P0, account=ACCT + "2")
    q2 = chainhook._queue(w2)
    with q2.cv:
        q2.active, q2.m = True, 2
    b = body(4, 50, None)
    chainhook.claim(w2, b)
    t("rule off: the payer carries no claim epoch", "ce" not in b["pq"] and b["pq"]["c"] == 2)

    print(f"{ok} of {ok + len(fails)} passed" + ("" if not fails else "; FAILED: " + "; ".join(fails)), flush=True)
    return 0 if not fails else 1

if __name__ == "__main__":
    sys.exit(main())
