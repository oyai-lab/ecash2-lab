import ast
import time
from dataclasses import dataclass, field

from nacl.secret import SecretBox

from . import zk
from .auctionkey import AuctionShort, _k, _lagrange0, partial_ok
from .sumclear import COPIES, HELPERS

SHORT = "short"

@dataclass
class OpenReport:
    helpers: int
    copies: int
    boxes: int
    redone: list = field(default_factory=list)
    wrong: list = field(default_factory=list)
    helper_s: float = 0.0

def _decrypt(box: bytes, parts: dict):

    xs = sorted(parts)
    shared = None
    for i, lam in zip(xs, _lagrange0(xs)):
        term = zk.pt(parts[i][0]) * zk.sc(lam)
        shared = term if shared is None else shared + term
    try:
        o = ast.literal_eval(SecretBox(_k(shared)).decrypt(box[zk.PT:]).decode())
    except Exception:
        return None
    return o if isinstance(o, tuple) else None

def helper_open(key, box: bytes):

    box = bytes(box)
    try:
        zk.pt(box[:zk.PT])
    except Exception:
        return {}, None
    good = {}
    for nd in key.nodes:
        if len(good) == key.t:
            break
        part = key._ask(nd, box)
        if part is not None and partial_ok(nd.i, key.Y[nd.i], box, part):
            good[nd.i] = part
    if len(good) < key.t:
        return good, SHORT
    return good, _decrypt(box, good)

def check_open(key, box: bytes, res) -> bool:

    try:
        parts, got = res
        box = bytes(box)
        if got is SHORT or got == SHORT:
            return False
        try:
            zk.pt(box[:zk.PT])
        except Exception:
            return got is None and not parts
        if not isinstance(parts, dict) or len(parts) != key.t:
            return False
        for i, part in parts.items():
            if type(i) is not int or i not in key.Y or not partial_ok(i, key.Y[i], box, part):
                return False
        mine = _decrypt(box, parts)
        return mine == (tuple(got) if isinstance(got, (tuple, list)) else got)
    except Exception:
        return False

def open_helped(key, boxes: dict, helpers: int = HELPERS, copies: int = COPIES, bad=None):

    bad = bad or {}
    order = list(boxes)
    rep = OpenReport(helpers, copies, len(order))
    out = {}
    for k, c in enumerate(order):
        box = bytes(boxes[c])
        share = k % helpers
        taken = False
        for cp in range(copies):
            h = share * copies + cp
            t1 = time.perf_counter()
            res = helper_open(key, box)
            rep.helper_s += time.perf_counter() - t1
            if h in bad:
                res = bad[h](key, c, box, res)
            if res is None:
                continue
            if check_open(key, box, res):
                out[c] = None if res[1] is None else tuple(res[1])
                taken = True
                break
            if not (isinstance(res, tuple) and len(res) == 2 and res[1] == SHORT):
                rep.wrong.append((h, box[:8].hex()))
        if not taken:
            rep.redone.append(c)
            try:
                out[c] = key.unseal(box)
            except AuctionShort:
                raise
            except ValueError:
                out[c] = None
    return out, rep
