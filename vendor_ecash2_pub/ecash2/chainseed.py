from . import bls

def _core():
    from . import core
    return core

def canonical(P) -> bool:

    return bool(getattr(P, "canonical_jury", False)) and on(P)

def on(P) -> bool:
    return bool(getattr(P, "chain_seed", False)) and bool(getattr(P, "seed_table", False))

def chain_msg(account, index, link: bytes, bd: bytes) -> bytes:
    return _core().H("chain-msg", account, index, link, bd)

def root_link(head: dict) -> bytes:
    return _core().H("chain-root", head["account"], head["beacon"])

def _store(roster) -> dict:
    return roster.__dict__.setdefault("chain_links", {})

def head_link(P, roster, head: dict) -> bytes:

    c = _core()
    if head.get("genesis"):
        return root_link(head)
    got = _store(roster).get(c.head_digest(head).hex())
    if got is None:
        raise c.Refused("chain_seed: the head's link is not known (the certificate that made it has not been seen)")
    return got

def seed(P, roster, head: dict) -> bytes:

    c = _core()
    if head.get("genesis"):
        return c.H("seed-table", head["account"], head["index"], head["beacon"])
    if canonical(P):
        return c.H("canon-seed", head["account"], head["index"], head["beacon"])
    return c.H("chain-seed", head["account"], head["index"], head["beacon"], head_link(P, roster, head))

def sign_link(P, roster, bsk, body: dict) -> "str | None":

    if canonical(P):
        return None
    old = body["old_head"]
    try:
        link = head_link(P, roster, old)
    except Exception:
        return None
    return bls.sign(bsk, chain_msg(old["account"], old["index"], link, _core().body_digest(body))).hex()

def link_from_cert(P, roster, cert) -> "tuple[bytes, str] | None":

    c = _core()
    if canonical(P):
        return None
    old = cert.body["old_head"]
    prev = head_link(P, roster, old)
    places = c.signer_places(P, roster, old)
    counted = set(c.valid_signers(P, roster, cert, places))
    e = c.key_epoch(P, roster, cert.body)
    msg = chain_msg(old["account"], old["index"], prev, cert.digest())
    for seat in places:
        if seat not in counted:
            continue
        s = cert.sigs.get(seat)
        sig = s.get("link") if isinstance(s, dict) else None
        pk = roster.bls_key(e, seat)
        if not isinstance(sig, str) or pk is None:
            continue
        try:
            if bls.verify(pk, msg, bytes.fromhex(sig)):
                return c.H("chain-link", prev, seat, bytes.fromhex(sig)), seat
        except Exception:
            continue
    return None

def record(P, roster, cert) -> "bytes | None":

    c = _core()
    got = link_from_cert(P, roster, cert)
    if got is None:
        return None
    key = c.head_digest(cert.body["new_head"]).hex()
    st = _store(roster)
    if key in st and st[key] != got[0]:
        roster.__dict__["chain_conflicts"] = roster.__dict__.get("chain_conflicts", 0) + 1
        return st[key]
    st[key] = got[0]
    return got[0]

def trim(P, roster, cert) -> int:

    got = link_from_cert(P, roster, cert)
    if got is None or not isinstance(cert.sigs, dict):
        return 0
    cut = 0
    for seat, s in list(cert.sigs.items()):
        if seat != got[1] and isinstance(s, dict) and "link" in s:
            cut += len(s["link"]) // 2
            cert.sigs[seat] = {k: v for k, v in s.items() if k != "link"}
    return cut
