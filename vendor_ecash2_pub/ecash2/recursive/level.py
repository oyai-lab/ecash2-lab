import threading

CLASSICAL, PROVEN, RECURSIVE = 0, 1, 2
NAMES = {CLASSICAL: "classical", PROVEN: "proven (step proof from the opening)",
         RECURSIVE: "recursive (step and chain proof back to the opening)"}
STATED: dict = {}
LEVELS = STATED
STATS = {"set": 0, "refused": 0, "wallet_refused": 0}
_lock = threading.Lock()

def on(P) -> bool:
    return bool(getattr(P, "account_level", False))

def proven_rank(P) -> int:
    return RECURSIVE if getattr(P, "recursive_proof", False) else PROVEN

def is_opening(body: dict) -> bool:
    old = body.get("old_head", {})
    return old.get("genesis") is True and old.get("index") == 0

def body_rank(P, body: dict) -> int:

    return proven_rank(P) if isinstance(body.get("pq"), dict) else CLASSICAL

def account_rank(P, cert) -> "int | None":

    body = cert.body
    if is_opening(body):
        return body_rank(P, body)
    prev = getattr(cert, "prev", None)
    pb = getattr(prev, "body", None)
    if not isinstance(pb, dict) or pb.get("new_head") != body.get("old_head"):
        return None
    return body_rank(P, pb)

def rank_of(account) -> int:

    return STATED.get(account, CLASSICAL)

def _payer_rank(P, fold) -> "int | None":

    if not isinstance(fold, dict) or fold.get("kind") != "credit":
        return None
    c = fold.get("cert_obj")
    b = getattr(c, "body", None)
    return body_rank(P, b) if isinstance(b, dict) else None

def check(P, cert) -> "str | None":

    body = cert.body
    r = account_rank(P, cert)
    why = None
    if r is None:
        why = "no certified predecessor to read the account's level from (section 47)"
    elif not is_opening(body):
        has = isinstance(body.get("pq"), dict)
        if r > CLASSICAL and not has:
            why = (f"an account of level {NAMES[r]} pays without the step proof; its level holds from its first "
                   "payment on")
        elif r == CLASSICAL and has:
            why = ("a classical account's payment carries the step proof; its level holds from its first payment on, "
                   "and quantum-safe money takes a new account")
    if why is None:
        for f in list(getattr(cert, "folds", None) or []):
            pr = _payer_rank(P, f)
            if pr is not None and pr > r:
                why = (f"money of level {NAMES[pr]} folded into an account of level {NAMES[r]} "
                       "")
                break
    if why is not None:
        STATS["refused"] += 1
    return why

def payer_check(wallet, outputs) -> None:

    P = wallet.P
    if not on(P):
        return
    mine = CLASSICAL if getattr(wallet, "level_choice", None) == 0 else proven_rank(P)
    last = getattr(wallet, "last", None)
    if last is not None and isinstance(getattr(last, "body", None), dict):
        mine = body_rank(P, last.body)
    for o in outputs or []:
        p = o.get("payee") if isinstance(o, dict) else None
        if isinstance(p, str) and p in STATED and STATED[p] < mine:
            STATS["wallet_refused"] += 1
            from ..core import Refused
            raise Refused(f"a payment of level {NAMES[mine]} to an account of level {NAMES[STATED[p]]} "
                          "")

WALLET_GUARD = True

def scope_guard(wallet, why: str) -> None:

    if not WALLET_GUARD or getattr(wallet, "level_choice", None) == 0:
        return
    last = getattr(wallet, "last", None)
    if last is not None and isinstance(getattr(last, "body", None), dict) and body_rank(wallet.P, last.body) == 0:
        return
    STATS["wallet_refused"] += 1
    from ..core import Refused
    raise Refused(f"a proven account's payment its step proof cannot cover ({why}); its level holds from its first "
                  "payment on; refused by its own wallet, nothing sent")

def commit(P, cert) -> None:

    body = cert.body
    if not is_opening(body):
        return
    acct = body.get("old_head", {}).get("account")
    with _lock:
        if acct not in STATED:
            STATED[acct] = body_rank(P, body)
            STATS["set"] += 1
