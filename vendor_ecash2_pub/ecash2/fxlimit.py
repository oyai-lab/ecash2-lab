import math
import hashlib
import threading
from dataclasses import dataclass, field
from fractions import Fraction

from nacl.exceptions import BadSignatureError
from nacl.signing import SigningKey, VerifyKey

from .core import H, Refused

CERT_TAG = "fx-limit-cert"
CONV_TAG = "fx-conversion"
CONV_CERT_TAG = "fx-conversion-cert"
CERT_POOL_TAG = "fx-limit-cert-pool"
ONE_POOL = "all"
SCALE = 10**18

def node_limit_usd(cap_usd, signers, pool) -> Fraction:

    if pool <= 0 or signers <= 0 or signers > pool or cap_usd < 0:
        raise ValueError("need 0 < signers <= pool and a cap not below zero")
    return Fraction(cap_usd) * signers / pool

def total_bound(signers, jury, corrupt_seats, corrupt_frac=Fraction(1, 3)):

    h = signers - corrupt_seats
    if h <= 0 or signers > jury:
        raise ValueError("no honest signature is needed: nothing bounds the total")
    whole = Fraction(signers, h)
    return whole, (1 - Fraction(corrupt_frac)) * whole

def limits_in_currencies(limit_usd, q) -> list:

    return [int(Fraction(limit_usd) * SCALE // x) for x in q]

@dataclass
class LimitCert:

    round: int
    prices: tuple
    limits: dict
    sigs: dict = field(default_factory=dict)
    pooled: bool = False
    pool_epoch: int | None = None

    def digest(self) -> bytes:
        rows = tuple(sorted((n, tuple(v)) for n, v in self.limits.items()))
        if self.pooled:
            return H(CERT_POOL_TAG, self.round, tuple(self.prices), self.pool_epoch, rows)
        return H(CERT_TAG, self.round, tuple(self.prices), rows)

    def row(self, node, pool=None):

        if self.pooled:
            return None if pool is None else self.limits.get(pool)
        return self.limits.get(node)

def seat_pool(roster, seat, epoch):

    if roster is None or not (type(epoch) is int and 0 <= epoch < len(roster.epochs)):
        return None
    if seat not in roster.epochs[epoch]:
        return None
    tp = getattr(roster, "tier_pools", None)
    if tp is None:
        return ONE_POOL
    got = tp.layout(roster, epoch)["seat"].get(seat)
    return None if got is None else f"{got[0]}:{got[1]}"

def _seat_sk(lab, e, s):

    vk = lab.roster.key(e, s)
    c = lab.net.checkers[s]
    cands = [c.sk] + list(getattr(c, "ring", {}).values())
    sk = next((k for k in cands if vk is not None and k.verify_key.encode() == vk.encode()), None)
    if sk is None:
        raise ValueError(f"seat {s}: holds no key the roster lists for it in epoch {e}")
    return sk

class AuctionConsensus:

    def __init__(self, members=7, keys=None):
        self.keys = keys or {f"auc{i}": SigningKey.generate() for i in range(members)}
        self.vks = {m: k.verify_key for m, k in self.keys.items()}
        self.epoch = None

    @classmethod
    def drawn(cls, lab, epoch=None, size=128):

        R = lab.roster
        e = R.current() if epoch is None else epoch
        dg = R.digest(e)
        dg = dg.encode() if isinstance(dg, str) else bytes(dg)
        rank = sorted(R.epochs[e], key=lambda seat: hashlib.sha256(b"auction-consensus" + dg + seat.encode()).digest())
        members = rank[:min(int(size), len(rank))]
        c = cls(keys={m: _seat_sk(lab, e, m) for m in members})
        c.epoch = e
        return c

    def issue(self, rnd, q, nodes, limit_usd, signers=None, pools=None, pool_epoch=None) -> LimitCert:

        if pools is not None:
            rows = {p: tuple(limits_in_currencies(lu, q)) for p, lu in pools.items()}
            cert = LimitCert(int(rnd), tuple(int(x) for x in q), rows, pooled=True, pool_epoch=pool_epoch)
        else:
            per = tuple(limits_in_currencies(limit_usd, q))
            cert = LimitCert(int(rnd), tuple(int(x) for x in q), {n: per for n in nodes})
        d = cert.digest()
        for m in (signers if signers is not None else self.keys):
            cert.sigs[m] = self.keys[m].sign(d).signature
        return cert

def cert_ok(cert: LimitCert, vks: dict) -> bool:

    d = cert.digest()
    good = 0
    for m, s in cert.sigs.items():
        vk = vks.get(m)
        if vk is None:
            continue
        try:
            vk.verify(d, s)
            good += 1
        except BadSignatureError:
            pass
    return 3 * good > 2 * len(vks)

def conversion_msg(rnd, node, conv_id, sell, buy, amount, cert=None) -> bytes:

    if cert is None:
        return H(CONV_TAG, rnd, node, conv_id, sell, buy, amount)
    return H(CONV_CERT_TAG, bytes(cert), rnd, node, conv_id, sell, buy, amount)

def double_cert_signers(c1: LimitCert, c2: LimitCert, vks: dict) -> list:

    if c1.round != c2.round or c1.digest() == c2.digest() or not (cert_ok(c1, vks) and cert_ok(c2, vks)):
        return []
    d1, d2, out = c1.digest(), c2.digest(), []
    for m in sorted(set(c1.sigs) & set(c2.sigs)):
        vk = vks.get(m)
        if vk is None:
            continue
        try:
            vk.verify(d1, c1.sigs[m])
            vk.verify(d2, c2.sigs[m])
        except BadSignatureError:
            continue
        out.append(m)
    return out

def burn_double_cert(roster, c1: LimitCert, c2: LimitCert, auction_vks: dict, epoch: int):

    from .core import burn
    if not (type(epoch) is int and 0 <= epoch < len(roster.epochs)):
        return None
    seats = []
    for m in double_cert_signers(c1, c2, auction_vks):
        rk = roster.key(epoch, m)
        if rk is not None and bytes(rk) == bytes(auction_vks[m]):
            seats.append(m)
    if not seats:
        return None
    return burn(roster, seats, epoch=epoch)

class NodeLimiter:

    def __init__(self, node, auction_vks, sk=None, bind=False):
        self.node = node
        self.bind = bool(bind)
        self.cert_d = None
        self.sk = sk or SigningKey.generate()
        self.vk = self.sk.verify_key
        self.avks = auction_vks
        self.cert = None
        self.used = []
        self.signed = set()
        self.log = []
        self.eps = []
        self.epoch = None
        self.pool = None
        self.lock = threading.Lock()

    def rekey(self, sk, epoch):

        with self.lock:
            self.sk = sk
            self.vk = sk.verify_key if sk is not None else None
            self.epoch = epoch

    def install(self, cert: LimitCert):
        with self.lock:
            if not cert_ok(cert, self.avks):
                raise Refused("limit certificate not signed by the auction consensus")
            if self.cert is not None and cert.round <= self.cert.round:
                raise Refused("not a later round")
            if cert.row(self.node, self.pool) is None:
                raise Refused("no limit for this node")
            self.cert = cert
            self.cert_d = cert.digest() if self.bind else None
            self.used = [0] * len(cert.prices)
            self.signed = set()
            self.log = []
            self.eps = []

    def room(self, cur) -> int:
        with self.lock:
            return self.cert.row(self.node, self.pool)[cur] - self.used[cur] if self.cert else 0

    def sign(self, conv_id, sell, buy, amount) -> bytes:

        if not (type(amount) is int and amount > 0):
            raise Refused("the amount is not a positive whole number")
        with self.lock:
            if self.cert is None:
                raise Refused("no limit certificate this round")
            if self.sk is None:
                raise Refused("no key: this seat has no place in the present epoch")
            n = len(self.cert.prices)
            if not (0 <= sell < n and 0 <= buy < n and sell != buy):
                raise Refused("bad currency pair")
            if conv_id in self.signed:
                raise Refused("this conversion is already signed")
            if self.used[sell] + amount > self.cert.row(self.node, self.pool)[sell]:
                raise Refused("past this node's conversion limit")
            self.used[sell] += amount
            self.signed.add(conv_id)
            sig = self.sk.sign(conversion_msg(self.cert.round, self.node, conv_id, sell, buy, amount,
                                              cert=self.cert_d)).signature
            self.log.append((conv_id, sell, buy, amount, sig))
            self.eps.append(self.epoch)
            return sig

def overlimit_evidence(cert: LimitCert, auction_vks: dict, node, node_vk: VerifyKey, items, bind=False, pool=None):

    if not cert_ok(cert, auction_vks):
        return None
    row = cert.row(node, pool)
    if row is None:
        return None
    cd = cert.digest() if bind else None
    n = len(cert.prices)
    tot = [0] * n
    seen = set()
    for it in items:
        if len(it) == 6:
            conv_id, sell, buy, amount, sig, ep = it
        elif len(it) == 5:
            (conv_id, sell, buy, amount, sig), ep = it, None
        else:
            return None
        if conv_id in seen or not (type(amount) is int and amount > 0) or not (0 <= sell < n and 0 <= buy < n):
            return None
        vk = node_vk.get(ep) if isinstance(node_vk, dict) else node_vk
        if vk is None:
            return None
        try:
            vk.verify(conversion_msg(cert.round, node, conv_id, sell, buy, amount, cert=cd), sig)
        except BadSignatureError:
            return None
        seen.add(conv_id)
        tot[sell] += amount
    for c in range(n):
        if tot[c] > row[c]:
            return c
    return None

def holder_chain(roster, seat, epoch: int) -> list:

    k = roster.epochs[epoch].get(seat)
    if k is None:
        return []
    cur = roster.bond_key.get(seat)
    if cur is not None and k in roster.key_chain(seat, cur):
        return roster.key_chain(seat, cur)
    for (s, was) in list(roster.past_bonds):
        if s == seat and k in roster.key_chain(seat, was):
            return roster.key_chain(seat, was)
    return [k]

def burn_overlimit(roster, cert: LimitCert, auction_vks: dict, seat, items, epoch: int, bind=False):

    from .core import burn
    ne = len(roster.epochs)
    if not (type(epoch) is int and 0 <= epoch < ne):
        return None
    norm, vks = [], {}
    for it in items:
        if len(it) == 5:
            it = (*it, epoch)
        if len(it) != 6:
            return None
        ep = epoch if it[5] is None else it[5]
        if not (type(ep) is int and 0 <= ep < ne):
            return None
        if ep not in vks:
            vk = roster.key(ep, seat)
            if vk is None:
                return None
            vks[ep] = VerifyKey(bytes(vk))
        norm.append((*it[:5], ep))
    if roster.key(epoch, seat) is None:
        return None
    chain = set(holder_chain(roster, seat, epoch))
    if any(roster.epochs[ep].get(seat) not in chain for ep in vks):
        return None
    pool = seat_pool(roster, seat, cert.pool_epoch) if cert.pooled else None
    if overlimit_evidence(cert, auction_vks, seat, vks, norm, bind=bind, pool=pool) is None:
        return None
    return burn(roster, [seat], epoch=epoch)

class LimitBoard:

    def __init__(self, nodes, cap_usd, signers=86, jury=128, consensus=None, keys=None, bind=False, pools=None,
                 pool_caps=None):

        nodes = list(nodes)
        if len(set(nodes)) != len(nodes) or len(nodes) < jury:
            raise ValueError("nodes must be distinct and fill a jury")
        if keys is not None and set(keys) != set(nodes):
            raise ValueError("keys must name every node and no other")
        self.signers, self.jury = signers, jury
        self.cap = Fraction(cap_usd)
        self.limit_usd = node_limit_usd(self.cap, signers, len(nodes))
        self.auction = consensus or AuctionConsensus()
        self.size = None
        self.bind = bool(bind)
        self.nodes = {n: NodeLimiter(n, self.auction.vks, sk=(keys or {}).get(n), bind=bind) for n in nodes}
        self.double_burn = False
        self.epoch = None
        self.round = 0
        self.cert = None
        self._next_id = 0
        self.lock = threading.Lock()
        self.pooled = pools is not None
        self.pool_epoch = None
        self.pool_caps = dict(pool_caps) if pool_caps is not None else None
        self._pending_pools = None
        if self.pooled:
            self._set_pools(pools)

    def _set_pools(self, pools):
        if set(pools) != set(self.nodes):
            raise ValueError("pools must name every node and no other")
        self.pools = dict(pools)
        for n, lim in self.nodes.items():
            lim.pool = self.pools[n]

    def pool_limits(self) -> dict:

        size = {}
        for p in self.pools.values():
            if p is not None:
                size[p] = size.get(p, 0) + 1
        if self.pool_caps is None:
            return {p: self.limit_usd for p in size}
        return {p: node_limit_usd(self.pool_caps[p], min(self.signers, k), k) for p, k in size.items()}

    def limit_of(self, node, cur):

        return self.cert.row(node, self.nodes[node].pool)[cur]

    @classmethod
    def from_lab(cls, lab, cap_usd, signers=86, jury=128, consensus=None, epoch=None):

        R = lab.roster
        e = R.current() if epoch is None else epoch
        seats = sorted(R.epochs[e])
        keys = {}
        for s in seats:
            sk = lab.net.checkers[s].sk
            vk = R.key(e, s)
            if vk is None or vk.encode() != sk.verify_key.encode():
                raise ValueError(f"seat {s}: its checker key is not its roster key in epoch {e}")
            keys[s] = sk
        size = None
        if consensus is None and getattr(lab.P, "auction_drawn", False):
            size = lab.P.auction_size
            consensus = AuctionConsensus.drawn(lab, e, size)
        pools = None
        if getattr(lab.P, "auction_pool_limits", False):
            pools = {s: seat_pool(R, s, e) for s in seats}
        b = cls(seats, cap_usd, signers=signers, jury=jury, consensus=consensus, keys=keys,
                bind=getattr(lab.P, "auction_cert_bind", False), pools=pools)
        b.pool_epoch = e if pools is not None else None
        b.size = size
        b.double_burn = bool(getattr(lab.P, "auction_double_burn", False))
        b.epoch = e
        for lim in b.nodes.values():
            lim.epoch = e
        return b

    def burn_node(self, roster, seat, cert=None, epoch=None):

        return burn_overlimit(roster, self.cert if cert is None else cert, self.auction.vks, seat,
                              self.evidence(seat, epochs=True), self.epoch if epoch is None else epoch,
                              bind=self.bind)

    def burn_double(self, roster, c1, c2, vks=None, epoch=None):

        if not self.double_burn:
            return None
        e = getattr(self.auction, "epoch", None) if epoch is None else epoch
        if e is None:
            return None
        return burn_double_cert(roster, c1, c2, self.auction.vks if vks is None else vks, e)

    def evidence(self, node, epochs=False):

        lim = self.nodes[node]
        with lim.lock:
            if epochs:
                return [(*x, e) for x, e in zip(lim.log, lim.eps)]
            return list(lim.log)

    def rekey(self, lab, epoch=None):

        R = lab.roster
        e = R.current() if epoch is None else epoch
        moves = {}
        for s in self.nodes:
            if R.key(e, s) is None:
                moves[s] = None
                continue
            moves[s] = _seat_sk(lab, e, s)
        for s, sk in moves.items():
            self.nodes[s].rekey(sk, e)
        if self.pooled and self.pool_epoch is not None and e != self.pool_epoch:
            self._pending_pools = ({s: seat_pool(R, s, e) for s in self.nodes}, e)
        if getattr(self.auction, "epoch", None) is not None and self.auction.epoch != e:
            self.auction = AuctionConsensus.drawn(lab, e, len(self.auction.keys) if self.size is None else self.size)
            for lim in self.nodes.values():
                lim.avks = self.auction.vks
        self.epoch = e
        return e

    def new_round(self, q):

        self.round += 1
        if not self.pooled:
            self.cert = self.auction.issue(self.round, q, list(self.nodes), self.limit_usd)
            for lim in self.nodes.values():
                lim.install(self.cert)
            return self.cert
        if self._pending_pools is not None:
            pools, self.pool_epoch = self._pending_pools
            self._pending_pools = None
            self._set_pools(pools)
        self.cert = self.auction.issue(self.round, q, None, None, pools=self.pool_limits(),
                                       pool_epoch=self.pool_epoch)
        for lim in self.nodes.values():
            if lim.pool is None:
                with lim.lock:
                    lim.cert = None
                continue
            lim.install(self.cert)
        return self.cert

    def conv_id(self):
        with self.lock:
            self._next_id += 1
            return f"r{self.round}c{self._next_id}"

    def sign(self, jury, sell, buy, amount):

        if len(jury) != self.jury or len(set(jury)) != self.jury:
            raise ValueError(f"a jury is {self.jury} distinct nodes")
        cid = self.conv_id()
        sigs = {}
        for n in jury:
            if len(sigs) >= self.signers:
                break
            try:
                sigs[n] = self.nodes[n].sign(cid, sell, buy, amount)
            except Refused:
                pass
        return cid, sigs, len(sigs) >= self.signers
