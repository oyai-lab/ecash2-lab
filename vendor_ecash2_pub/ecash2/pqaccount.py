from __future__ import annotations

def _carries(cert) -> bool:
    from .recursive import hook
    return cert is not None and hook._hq(cert) is not None

def _zero_opening(P, roster, prev) -> bool:

    from . import core
    body = prev.body
    old = body.get("old_head", {})
    if not (old.get("genesis") is True and old.get("index") == 0):
        return False
    fl = body.get("folds", [])
    if not fl or any(not isinstance(f, dict) or f.get("kind") != "wire" or type(f.get("amount")) is not int
                     for f in fl):
        return False
    rate = (core.rate_at(P, roster, "USD", old.get("epoch", 0)) if roster is not None else None) or core.USD_RATE
    return sum(f["amount"] for f in fl) <= core.units_up(P.open_fee, rate) + core.units_up(P.min_fee, rate)

def account_pq(prev, P=None, roster=None) -> "bool | None":

    if prev is None or not isinstance(getattr(prev, "body", None), dict):
        return None
    if P is not None and _zero_opening(P, roster, prev):
        return None
    return _carries(prev)

def _pq_credits(folds) -> int:

    n = 0
    for f in folds or ():
        if isinstance(f, dict) and f.get("kind") == "credit" and _carries(f.get("cert_obj")):
            n += 1
    return n

DOWN = "pq_by_account: quantum-safe money folded into a body without the quantum-safe form (rule: money " \
       "never moves down in security into an account)"

def check(P, cert, roster=None) -> "str | None":

    if not getattr(P, "pq_by_account", False):
        return None
    body = getattr(cert, "body", None)
    if not isinstance(body, dict) or "balance_c" not in body.get("old_head", {}):
        return None
    if not _carries(cert) and _pq_credits(getattr(cert, "folds", None)):
        return DOWN
    prev = getattr(cert, "prev", None)
    pb = getattr(prev, "body", None)
    if not (isinstance(pb, dict) and pb.get("new_head") == body["old_head"]):
        return None
    if account_pq(prev, P, roster) and not _carries(cert):
        return "pq_by_account: this account carries the quantum-safe form from its first body; a body without it " \
               "is refused"
    return None

def wallet_gate(P, wallet, body: dict, folds) -> None:

    if not getattr(P, "pq_by_account", False):
        return
    from . import core
    from .recursive import hook
    why = hook.hidden_scope_why(P, body, wallet.last, folds)
    if why is not None and _pq_credits(folds):
        raise core.Refused(f"{DOWN}; this payment is outside the form ({why})")
    if not account_pq(getattr(wallet, "last", None), P, getattr(wallet, "roster", None)):
        return
    if why is not None:
        raise core.Refused(f"pq_by_account: this account is quantum-safe from its first body and this payment is "
                           f"outside the form ({why}); use another account")
