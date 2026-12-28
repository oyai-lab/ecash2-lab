import ctypes
import os
import threading

from nacl.exceptions import BadSignatureError

_HERE = os.path.dirname(os.path.abspath(__file__))
_lib = None

def lib():
    global _lib
    if _lib is None:
        path = os.environ.get("ECASH2_SIGBATCH") or \
            os.path.join(_HERE, "..", "native", "sigbatch", "target", "release", "libsigbatch.so")
        L = ctypes.CDLL(path)
        p, n = ctypes.c_char_p, ctypes.c_size_t
        ends = ctypes.POINTER(ctypes.c_uint64)
        L.sb_key_ok.argtypes, L.sb_key_ok.restype = [p], ctypes.c_int32
        L.sb_batch.argtypes, L.sb_batch.restype = [n, p, p, p, ends], ctypes.c_int32
        L.sb_each.argtypes, L.sb_each.restype = [n, p, p, p, ends, p], ctypes.c_int32
        _lib = L
    return _lib

def key_ok(key: bytes) -> bool:
    return isinstance(key, bytes) and len(key) == 32 and lib().sb_key_ok(key) == 1

def _shape(it) -> bool:
    return isinstance(it, (tuple, list)) and len(it) == 3 and all(isinstance(x, bytes) for x in it) and \
        len(it[0]) == 32 and len(it[2]) == 64

def _args(items):
    ends, at = (ctypes.c_uint64 * len(items))(), 0
    for i, (_, m, _) in enumerate(items):
        at += len(m)
        ends[i] = at
    return len(items), b"".join(i[0] for i in items), b"".join(i[2] for i in items), b"".join(i[1] for i in items), ends

def check_all(items: list) -> bool:

    if not items:
        return True
    r = lib().sb_batch(*_args(items))
    if r < 0:
        raise RuntimeError("sigbatch failed")
    return r == 1

def check_each(items: list) -> list:
    if not items:
        return []
    out = ctypes.create_string_buffer(len(items))
    if lib().sb_each(*_args(items), out) != 0:
        raise RuntimeError("sigbatch failed")
    return [b == 1 for b in out.raw]

def judge(items: list) -> list:

    good = [i for i, it in enumerate(items) if _shape(it)]
    its, out = [items[i] for i in good], [False] * len(items)
    for i, a in zip(good, [True] * len(its) if check_all(its) else check_each(its)):
        out[i] = a
    return out

class Key:

    def __init__(self, key: bytes):
        if not isinstance(key, bytes) or len(key) != 32:
            raise ValueError("a key is 32 bytes")
        self._k = key

    def encode(self) -> bytes:
        return self._k

    def __bytes__(self) -> bytes:
        return self._k

    def verify(self, msg: bytes, sig: bytes) -> bytes:
        if not isinstance(msg, bytes) or not isinstance(sig, bytes):
            raise TypeError("message and signature are bytes")
        if len(sig) != 64:
            raise ValueError("a signature is 64 bytes")
        if not check_each([(self._k, msg, sig)])[0]:
            raise BadSignatureError("signature does not hold")
        return msg

class SigBatcher:

    def __init__(self, most: int = 4096):
        if type(most) is not int or most < 1:
            raise ValueError("most must be 1 or more")
        self.most = most
        self.cv = threading.Condition()
        self.queue: list = []
        self.busy = False
        self.batches = self.checked = self.largest = self.split = 0

    def verify(self, items) -> list:
        slot = [list(items), None, None]
        if not slot[0]:
            return []
        with self.cv:
            self.queue.append(slot)
        while True:
            with self.cv:
                while slot[1] is None and slot[2] is None and self.busy:
                    self.cv.wait()
                if slot[1] is not None:
                    return slot[1]
                if slot[2] is not None:
                    return judge(slot[0])
                self.busy, take, n = True, [], 0
                while self.queue and (not take or n + len(self.queue[0][0]) <= self.most):
                    take.append(self.queue.pop(0))
                    n += len(take[-1][0])
            answers = None
            try:
                flat = [i for s in take for i in s[0]]
                if len(take) > 1 and all(map(_shape, flat)) and check_all(flat):
                    answers = [[True] * len(s[0]) for s in take]
                else:
                    answers = [judge(s[0]) for s in take]
            finally:
                with self.cv:
                    self.busy = False
                    for i, s in enumerate(take):
                        s[1], s[2] = (None, True) if answers is None else (answers[i], None)
                    self.batches += 1
                    self.checked += n
                    self.largest = max(self.largest, n)
                    self.split += len(take) > 1 and answers is not None and not all(all(a) for a in answers)
                    self.cv.notify_all()
