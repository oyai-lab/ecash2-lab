import hashlib
import os

def H(*parts):
    h = hashlib.sha256()
    for p in parts:
        b = p if isinstance(p, bytes) else str(p).encode()
        h.update(len(b).to_bytes(4, "big"))
        h.update(b)
    return h.digest()

def commitment(sid, i, x_i, msg):
    return H(b"gf-commit", sid, i, x_i, msg)

def sealed(msg, r):

    return H(b"gf-sealed", msg, r)

class Signer:

    STRIDE = 64
    _made = {}

    def __init__(self, sid, n=1024, seed=None):
        self.sid, self.n = sid, n
        kept = Signer._made.get((seed, n)) if seed else None
        if kept is None:
            x, kept = seed or os.urandom(32), {}
            kept[n] = x
            sha, pre = hashlib.sha256, (32).to_bytes(4, "big")
            for i in range(n - 1, -1, -1):
                x = sha(pre + x).digest() if len(x) == 32 else H(x)
                if i % self.STRIDE == 0:
                    kept[i] = x
            if seed:
                Signer._made[(seed, n)] = kept
        self.kept = kept
        self.next = 1

    def key(self, i):

        if not 0 <= i <= self.n:
            raise IndexError("no such step")
        j = min(-(-i // self.STRIDE) * self.STRIDE, self.n)
        x = self.kept[j]
        for _ in range(j - i):
            x = H(x)
        return x

    @property
    def anchor(self):
        return self.kept[0]

    def commit(self, msg):
        if self.next > self.n:
            raise ValueError("chain used up; register a new anchor")
        i = self.next
        self.next += 1
        return i, commitment(self.sid, i, self.key(i), msg)

    def commit_at(self, i, msg):
        if not 1 <= i <= self.n:
            raise ValueError("no such slot in this chain; register a new anchor")
        return commitment(self.sid, i, self.key(i), msg)

    def reveal(self, i):
        return self.key(i)

    def equivocate(self, i, msg):

        return commitment(self.sid, i, self.key(i), msg)

class Medium:

    def __init__(self):
        self.seq = 0
        self.anchors = {}
        self.commits = {}
        self.reveals = {}

    def register(self, sid, anchor):
        if sid in self.anchors:
            raise ValueError("seat already registered")
        self.anchors[sid] = (0, anchor)

    def post_commit(self, sid, i, c):
        if (sid, i) in self.reveals:
            return False
        self.seq += 1
        self.commits.setdefault((sid, i), []).append((self.seq, c))
        return True

    def post_reveal(self, sid, i, x_i):
        j, xj = self.anchors[sid]
        if i <= j or (sid, i) in self.reveals:
            return False
        y = x_i
        for _ in range(i - j):
            y = H(y)
        if y != xj:
            return False
        self.seq += 1
        self.reveals[(sid, i)] = (self.seq, x_i)
        self.anchors[sid] = (i, x_i)
        return True

def verify(medium, sid, i, msg):

    if (sid, i) not in medium.reveals:
        return False
    rseq, x_i = medium.reveals[(sid, i)]
    c = commitment(sid, i, x_i, msg)
    return any(s < rseq and cc == c for s, cc in medium.commits.get((sid, i), ()))

def guilt(anchor_chain_ok, sid, i, x_i, msg_a, msg_b, c_a, c_b):

    return (msg_a != msg_b and anchor_chain_ok(x_i)
            and commitment(sid, i, x_i, msg_a) == c_a and commitment(sid, i, x_i, msg_b) == c_b)

class TimedVerifier:

    def __init__(self, seat, bound_s, clock_offset_s=0.0, clock_trusted=True):
        self.seat = seat
        self.B = bound_s
        self.offset = clock_offset_s
        self.trusted = clock_trusted
        self.lengths = {}
        self.anchors = {}
        self.accepted = {}
        self.refusals = []
        self.timetable = {}
        self.ahead_s = 2.0
        self.per_slot = 1024

    def clock_ok(self):
        return self.trusted and abs(self.offset) <= self.B / 2

    def local(self, true_now):
        return true_now + self.offset

    def register(self, sid, anchor, n=None, t0=None, slot=None):

        if sid not in self.anchors and t0 is not None:
            if n is None or not slot or slot <= 0:
                raise ValueError("a timetable needs a chain length and a positive slot")
            self.timetable[sid] = (t0, slot)
        self.anchors.setdefault(sid, (0, anchor))
        self.lengths.setdefault(sid, n)

    def step_ok(self, sid, i):

        n = self.lengths.get(sid)
        return type(i) is int and i >= 1 and (n is None or i <= n)

    def receive_commit(self, sid, i, c, D, true_now):

        if not self.step_ok(sid, i):
            self.refusals.append(("step", sid, i))
            return False
        if not self.clock_ok():
            self.refusals.append(("clock", sid, i))
            return False
        tt = self.timetable.get(sid)
        if tt is not None:
            D = tt[0] + i * tt[1]
        if self.local(true_now) >= D - self.B:
            self.refusals.append(("late", sid, i))
            return False
        if tt is not None:
            if D - self.local(true_now) > self.ahead_s:
                self.refusals.append(("ahead", sid, i))
                return False
            kept = self.accepted.setdefault((sid, i), (set(), D))[0]
            if c not in kept and len(kept) >= self.per_slot:
                self.refusals.append(("full", sid, i))
                return False
            kept.add(c)
            return True
        if (sid, i) in self.accepted:
            self.refusals.append(("second", sid, i))
            return False
        self.accepted[(sid, i)] = (c, D)
        return True

    def check(self, sid, i, x_i, msg, true_now):

        if not self.clock_ok() or (sid, i) not in self.accepted or sid not in self.anchors:
            return False
        c, D = self.accepted[(sid, i)]
        if self.local(true_now) < D:
            return False
        j, xj = self.anchors[sid]
        if sid in self.timetable:
            if commitment(sid, i, x_i, msg) not in c:
                return False
            y = x_i if i > j else xj
            for _ in range(abs(i - j)):
                y = H(y)
            if y != (xj if i > j else x_i):
                return False
            if i > j:
                self.anchors[sid] = (i, x_i)
            return True
        if i <= j:
            return False
        y = x_i
        for _ in range(i - j):
            y = H(y)
        if y != xj or commitment(sid, i, x_i, msg) != c:
            return False
        self.anchors[sid] = (i, x_i)
        return True

def evidence(medium, sid, i):

    if (sid, i) not in medium.reveals:
        return []
    rseq, _ = medium.reveals[(sid, i)]
    return [c for s, c in medium.commits.get((sid, i), ()) if s < rseq]
