import hashlib
from dataclasses import dataclass, field

import numpy as np
from nacl.signing import SigningKey, VerifyKey

from .auctionkey import partial_ok
from .exchange import Book, AuctionRecord, clear, cut_back, units, verify_record
from .helpopen import _decrypt

def _h(*parts) -> bytes:
    return hashlib.sha256(repr(parts).encode()).digest()

def receipt_msg(ctx: str, c: str, box: bytes) -> bytes:
    return b"ecash2-auction-receipt" + _h(str(ctx), str(c), hashlib.sha256(bytes(box)).hexdigest())

@dataclass
class SignedRecord:
    ctx: str
    record: AuctionRecord
    failed: tuple
    shares: dict
    sig: bytes = b""

    def msg(self) -> bytes:
        r = self.record
        sh = sorted((str(c), sorted((int(i), tuple(bytes(x) if isinstance(x, (bytes, bytearray)) else x for x in p))
                                    for i, p in v.items())) for c, v in self.shares.items())
        return b"ecash2-auction-record" + _h(self.ctx, r.ref, r.bids, r.prices, r.bought, sorted(r.nets.items()),
                                             r.counter, r.clearing, r.cut, tuple(self.failed), sh)

class Committee:

    def __init__(self):
        self._sk = SigningKey.generate()
        self.vk = bytes(self._sk.verify_key)

    def sign(self, msg: bytes) -> bytes:
        return self._sk.sign(msg).signature

@dataclass
class Verdict:
    upheld: bool
    why: str
    diffs: list = field(default_factory=list)
    signers: str = ""

def _ok(vk: bytes, msg: bytes, sig: bytes) -> bool:
    try:
        VerifyKey(vk).verify(msg, sig)
        return True
    except Exception:
        return False

def _boundary(s, t, a, p, ex, n):

    out = [0] * n
    for i, x, e in zip(s.tolist(), a.tolist(), ex.tolist()):
        if e:
            out[i] += int(x)
    return out

def _clearing(rec_bids, ref, clearing, cut):
    b = np.array([o[1] for o in rec_bids])
    s = np.array([o[2] for o in rec_bids], int)
    t = np.array([o[3] for o in rec_bids], int)
    a = np.array([o[4] for o in rec_bids], np.int64)
    L = np.array([np.nan if o[5] is None else o[5] for o in rec_bids], float)
    if clearing == "sum":
        from .sumclear import clear_sum
        p, _, ex = clear_sum(s, t, a, L, ref=np.array(ref, float))
    else:
        p, _, ex = clear(s, t, a, L, ref=np.array(ref, float))
    if cut:
        a = np.array(cut_back(b, s, t, a, L, p, ex), np.int64)
    from .exchange import settle
    nets, counter = settle(b, s, t, a, p, ex, len(ref))
    return p, ex, counter, _boundary(s, t, a, p, ex, len(ref))

def adjudicate(opening, c: str, box: bytes, rsig: bytes, sr: SignedRecord, committee_vk: bytes, key_Y: dict,
               t: int) -> Verdict:

    signers = committee_vk.hex()[:16]
    box = bytes(box)
    if not _ok(committee_vk, receipt_msg(sr.ctx, c, box), rsig):
        return Verdict(False, "the receipt does not check for this round, commitment and box")
    if not _ok(committee_vk, sr.msg(), sr.sig):
        return Verdict(False, "the record is not signed by the auction consensus")
    try:
        o = tuple(opening)
        if len(o) != 6 or Book._digest(*o) != c:
            return Verdict(False, "the opening does not open the commitment")
    except Exception:
        return Verdict(False, "not an opening")
    rec = sr.record
    order = (c, str(o[0]), int(o[1]), int(o[2]), int(o[3]), None if o[4] is None else float(o[4]))
    listed = [k for k, x in enumerate(rec.bids) if x[0] == c]
    failed = dict(sr.failed)
    why_rec = verify_record(rec)
    if why_rec:
        return Verdict(True, "the record does not recompute: " + why_rec, [why_rec], signers)
    if listed:
        x = rec.bids[listed[0]]
        if tuple(x) != order:
            return Verdict(True, "the record states the order otherwise", [("order", x, order)], signers)
        return Verdict(False, "the record lists the order as it was opened, and recomputes")
    if c not in failed:
        return Verdict(True, "a receipted order is missing from the record", [("missing", c)], signers)
    parts = sr.shares.get(c)
    if not isinstance(parts, dict) or len(parts) != t or any(
            type(i) is not int or i not in key_Y or not partial_ok(i, key_Y[i], box, p) for i, p in parts.items()):
        return Verdict(True, "a sealed order listed as failed with no valid decryption shares", [("shares", c)],
                       signers)
    got = _decrypt(box, parts)
    if got != o:
        return Verdict(False, "the published shares show the box does not open to this order")

    diffs = [("disposition", c, failed[c], "opens to the order")]
    if rec.bids:
        p0, ex0, cnt0, bd0 = _clearing(rec.bids, rec.ref, rec.clearing, rec.cut is not None)
    else:
        p0, cnt0, bd0 = np.array(rec.ref, float), [0] * len(rec.ref), [0] * len(rec.ref)
    p1, ex1, cnt1, bd1 = _clearing(tuple(rec.bids) + (order,), rec.ref, rec.clearing, rec.cut is not None)
    if tuple(float(v) for v in p1) != tuple(float(v) for v in p0):
        diffs.append(("rates", tuple(float(v) for v in p0), tuple(float(v) for v in p1)))
    if [int(v) for v in cnt1] != [int(v) for v in cnt0]:
        diffs.append(("residual", [int(v) for v in cnt0], [int(v) for v in cnt1]))
    if bd1 != bd0:
        diffs.append(("boundary_total", bd0, bd1))
    if bool(ex1[-1]):
        diffs.append(("fill", c, "the order executes at the recomputed rates"))
    return Verdict(True, "a sealed order listed as failed opens to the complainant's order", diffs, signers)
