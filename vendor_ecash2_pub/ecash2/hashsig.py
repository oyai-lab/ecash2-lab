import hashlib
import json
import os
import threading

W, N, L1, L2 = 16, 32, 64, 3
L = L1 + L2
RESERVE = 16

def _h(*parts: bytes) -> bytes:
    x = hashlib.sha256()
    for p in parts:
        x.update(len(p).to_bytes(4, "big"))
        x.update(p)
    return x.digest()

def _at(layer: int, leaf: int) -> bytes:
    return layer.to_bytes(1, "big") + leaf.to_bytes(4, "big")

def _chain(seed: bytes, layer: int, leaf: int, i: int, x: bytes, start: int, steps: int) -> bytes:
    for j in range(start, start + steps):
        x = _h(b"wots-chain", seed, _at(layer, leaf), i.to_bytes(2, "big"), j.to_bytes(1, "big"), x)
    return x

def _digits(seed: bytes, layer: int, leaf: int, msg: bytes) -> list:
    d = _h(b"wots-msg", seed, _at(layer, leaf), msg)
    ds = []
    for b in d:
        ds += [b >> 4, b & 15]
    c = sum(W - 1 - x for x in ds)
    return ds + [(c >> 8) & 15, (c >> 4) & 15, c & 15]

def _leaf_pk(seed: bytes, layer: int, leaf: int, ends: list) -> bytes:
    return _h(b"wots-pk", seed, _at(layer, leaf), *ends)

def _node(seed: bytes, layer: int, level: int, index: int, left: bytes, right: bytes) -> bytes:

    return _h(b"tree", seed, layer.to_bytes(1, "big"), level.to_bytes(1, "big"), index.to_bytes(4, "big"), left, right)

def _top(seed: bytes, root: bytes, height: int, layers: int) -> bytes:
    return _h(b"top", seed, root, bytes([height, layers]))

def account_of(pub_seed: bytes, top: bytes) -> str:
    return _h(b"account-owner-ots", pub_seed, top).hex()

def leaf_of(sig: bytes) -> int:
    return int.from_bytes(sig[:4], "big")

class OwnerKey:

    def __init__(self, height: int = 8, secret: bytes = None, layers: int = 2, store: str = None):
        if not (1 <= height <= 16 and 1 <= layers and height * layers <= 32):
            raise ValueError("no such key shape")
        self.height, self.layers, self.store = height, layers, store
        self.secret = secret or os.urandom(32)
        self.pub_seed = _h(b"pub-seed", self.secret)
        self._lock = threading.Lock()
        self._trees, self._cache = {}, {}
        self._links = {}
        self.root = _top(self.pub_seed, self._tree(layers - 1, 0)[-1][0], height, layers)
        self.next, self.seen, self._kept = 0, -1, 0
        self.blocked = secret is not None and store is None
        if store is not None and os.path.exists(store):
            with open(store) as f:
                o = json.load(f)
            if o["root"] != self.root.hex():
                raise ValueError("the store is another key's")
            self.next = self._kept = o["next"]
            self.seen = o["seen"]
        elif store is not None and secret is not None:
            self.blocked = True

    def _sk(self, layer: int, leaf: int, i: int) -> bytes:
        return _h(b"wots-sk", self.secret, _at(layer, leaf), i.to_bytes(2, "big"))

    def _leaf(self, layer: int, leaf: int) -> bytes:
        return _leaf_pk(self.pub_seed, layer, leaf, [_chain(self.pub_seed, layer, leaf, i, self._sk(layer, leaf, i), 0,
                                                            W - 1) for i in range(L)])

    def _tree(self, layer: int, t: int) -> list:

        kept = self._trees.get(layer)
        if kept is None or kept[0] != t:
            first = t << self.height
            levels = [[self._leaf(layer, first + k) for k in range(1 << self.height)]]
            while len(levels[-1]) > 1:
                lv, up = levels[-1], len(levels)
                base = first >> up
                levels.append([_node(self.pub_seed, layer, up, base + k, lv[2 * k], lv[2 * k + 1])
                               for k in range(len(lv) // 2)])
            self._trees[layer] = kept = (t, levels)
        return kept[1]

    def _one(self, layer: int, leaf: int, msg: bytes) -> bytes:
        sig = [_chain(self.pub_seed, layer, leaf, i, self._sk(layer, leaf, i), 0, d)
               for i, d in enumerate(_digits(self.pub_seed, layer, leaf, msg))]
        k, path = leaf & ((1 << self.height) - 1), []
        for lv in self._tree(layer, leaf >> self.height)[:-1]:
            path.append(lv[k ^ 1])
            k >>= 1
        return b"".join(sig) + b"".join(path)

    @property
    def vk(self) -> bytes:
        return self.pub_seed + self.root

    @property
    def account(self) -> str:
        return account_of(self.pub_seed, self.root)

    @property
    def total(self) -> int:
        return 1 << (self.height * self.layers)

    @property
    def left(self) -> int:
        return self.total - self.next

    def _write(self):
        if self.store is None:
            return
        tmp = f"{self.store}.tmp"
        with open(tmp, "w") as f:
            json.dump({"root": self.root.hex(), "next": self._kept, "seen": self.seen}, f)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, self.store)
        d = os.open(os.path.dirname(os.path.abspath(self.store)), os.O_RDONLY)
        try:
            os.fsync(d)
        finally:
            os.close(d)

    def confirm(self, leaf: int):

        with self._lock:
            if type(leaf) is int and leaf >= self.next:
                self.blocked = True
            if type(leaf) is int and self.seen < leaf < self.next:
                self.seen = leaf
                self._write()

    def resume_after(self, leaf: int):

        with self._lock:
            if type(leaf) is not int or leaf < -1:
                raise ValueError("no such leaf")
            self.next = max(self.next, leaf + (1 << self.height) + 1)
            self.seen, self._kept = self.next - 1, self.next
            self._write()
            self.blocked = False

    def sign(self, msg: bytes) -> bytes:
        with self._lock:
            if msg in self._cache:
                return self._cache[msg]
            if self.blocked:
                raise ValueError("this key was rebuilt from its secret: say first which leaf was last seen")
            if self.next >= self.total:
                raise ValueError("the owner's one-time keys are used up")
            if self.next > self.seen + (1 << self.height):
                raise ValueError("too many signatures since the last certified payment")
            if self.store is not None and self.next >= self._kept:
                self._kept = min(self.total, self.next + RESERVE)
                self._write()
            leaf = self.next
            self.next += 1
            out = leaf.to_bytes(4, "big") + bytes([self.height, self.layers]) + self._one(0, leaf, msg)
            at = leaf
            for layer in range(1, self.layers):
                below, at = self._tree(layer - 1, at >> self.height)[-1][0], at >> self.height
                if self._links.get(layer, (None,))[0] != at:
                    self._links[layer] = (at, self._one(layer, at, below))
                out += self._links[layer][1]
            self._cache[msg] = out
            return out

def verify(vk: bytes, msg: bytes, sig: bytes) -> bool:

    if not isinstance(vk, bytes) or len(vk) != 2 * N or not isinstance(sig, bytes) or len(sig) < 6:
        return False
    seed, top, leaf, height, layers = vk[:N], vk[N:], leaf_of(sig), sig[4], sig[5]
    if not (1 <= height <= 16 and 1 <= layers and height * layers <= 32) or leaf >> (height * layers):
        return False
    one = (L + height) * N
    if len(sig) != 6 + layers * one:
        return False
    x = msg
    for layer in range(layers):
        part = [sig[6 + layer * one + i * N: 6 + layer * one + (i + 1) * N] for i in range(L + height)]
        ends = [_chain(seed, layer, leaf, i, c, d, W - 1 - d)
                for i, (c, d) in enumerate(zip(part[:L], _digits(seed, layer, leaf, x)))]
        x, k = _leaf_pk(seed, layer, leaf, ends), leaf
        for lv in range(height):
            sib = part[L + lv]
            x = _node(seed, layer, lv + 1, k >> 1, sib, x) if k & 1 else _node(seed, layer, lv + 1, k >> 1, x, sib)
            k >>= 1
        leaf >>= height
    return _top(seed, x, height, layers) == top
