import hashlib
import os
import queue
import threading
import time

from . import hook
from .chain import ChainProof as ChainProofCls
from .pq import PqError

QUERIES = int(os.environ.get("ECASH2_CHAIN_Q", "0"))
CHAINS: dict = {}
NUMS: dict = {}
SEEDS: dict = {}
HEADS: dict = {}
DISK: dict = {}
STORE_DIR = os.environ.get("ECASH2_CHAIN_STORE")
ENDS: dict = {}
PIN_DIR = os.environ.get("ECASH2_CHAIN_PIN_DIR")
_PIN_READY: set = set()
STATS = {"steps": 0, "step_s": [], "checked": 0, "check_s": [], "refused": 0, "waited_s": [], "broken": 0}
_lock = threading.Lock()
_procs: dict = {}

def proc(role: str, hidden: bool = False):

    from .chain import BIN, HBIN, ChainStep
    key = ("h" + role) if hidden else role
    binary = HBIN if hidden else BIN
    kw = {}
    if PIN_DIR:
        pin = os.path.join(PIN_DIR, f"{os.path.basename(binary)}_{hook.WIDE_CAP}_q{QUERIES}.pin")
        if role == "checker":
            if key not in _PIN_READY:
                proc("payer", hidden).verifiers()
                _PIN_READY.add(key)
            kw = dict(pinned=pin)
        else:
            kw = dict(pin_out=pin)
    with _lock:
        mk = lambda: ChainStep(hook.WIDE_CAP, QUERIES, binary=binary, **kw)
        if role == "checker" and hook.CHECKER_PROCS > 1:
            ps = _procs.get(("pool", key))
            if ps is None:
                ps = _procs[("pool", key)] = [None] * hook.CHECKER_PROCS
            for i, q in enumerate(ps):
                if q is None or q.p.poll() is not None:
                    ps[i] = mk()
            return hook.pick(ps)
        p = _procs.get(key)
        if p is None or p.p.poll() is not None:
            p = _procs[key] = mk()
        return p

def warm(P=None) -> None:

    import concurrent.futures as cf

    with cf.ThreadPoolExecutor(1 if QUERIES is None or QUERIES > 32 else 4) as ex:
        hid = (False, True) if getattr(P, "pq_hidden_form", False) else (False,)
        fs = [ex.submit(lambda r=r, h=h: proc(r, h).verifiers()) for r in ("payer", "checker") for h in hid]

        fs += [ex.submit(lambda r=r: hook.proc(r, hook.WIDE_CAP).verifier()) for r in ("payer", "checker")]
        for f in fs:
            f.result()

        pools = [q for d in (_procs, hook._procs) for k, v in list(d.items()) if isinstance(v, list) for q in v]
        for f in [ex.submit(lambda q=q: q.verifiers() if hasattr(q, "verifiers") else q.verifier()) for q in pools]:
            f.result()

def close_all():
    with _lock:
        for p in _procs.values():
            for q in (p if isinstance(p, list) else [p]):
                try:
                    q.close()
                except Exception:
                    pass
        _procs.clear()

def _handle(account: str) -> str:
    return hashlib.sha256(account.encode()).hexdigest()[:32]

def lag(P) -> "int | None":

    v = getattr(P, "recursive_lag", 4)
    return None if v is None else int(v)

def progress(P) -> "int | None":

    v = getattr(P, "recursive_progress", None)
    return None if v is None else int(v)

def _epoch(body) -> int:

    return body["new_head"]["epoch"]

class _Queue:

    def __init__(self, account: str, hidden: bool = False):
        self.account = account
        self.hidden = hidden
        self.q: queue.Queue = queue.Queue()
        self.m = 0
        self.active = False
        self.pending = 0
        self.claims: dict = {}
        self.todo: list = []
        self.ended = False
        self.loading = False
        self.pending_load = None
        self.cv = threading.Condition()
        self.err = None
        threading.Thread(target=self._run, daemon=True).start()

    def put(self, old_index: int, opening: bool, nums: list) -> None:
        with self.cv:
            if opening:
                self.active = True
            elif not self.active:
                return
            self.pending += 1
            self.todo.append((old_index, opening, list(nums)))
        self.q.put((old_index, opening, nums))

    def _run(self):
        while True:
            old_index, opening, nums = self.q.get()
            if old_index is None:
                self._load()
                continue
            c, err = None, None
            try:
                t = time.monotonic()
                if opening:
                    c = proc("payer", self.hidden).open(_handle(self.account), nums)
                elif self.m == old_index and self.m > 0:
                    c = proc("payer", self.hidden).next(_handle(self.account), nums)
                else:
                    STATS["broken"] += 1
                if c is not None:
                    STATS["step_s"].append(time.monotonic() - t)
                    STATS["steps"] += 1
                    CHAINS[(self.account, old_index + 1)] = c
                    NUMS[(self.account, old_index + 1)] = list(nums)
            except BaseException as e:
                err = e
            saved = None
            if c is not None:
                try:
                    saved = proc("payer", self.hidden).save(_handle(self.account))
                except PqError:
                    saved = None
            with self.cv:
                self.pending -= 1
                if self.todo and self.todo[0][0] == old_index:
                    self.todo.pop(0)
                if c is not None:
                    self.m = old_index + 1
                    if saved is not None:
                        self.saved = saved
                else:
                    self.m, self.active = 0, False
                    self.err = err if err is not None else self.err
                self.cv.notify_all()
            _persist(self, proof=c is not None)

    def _load(self) -> None:

        stage, stmt, b, m = self.pending_load
        t = time.monotonic()
        try:
            proc("payer", self.hidden).load(_handle(self.account), (stage, stmt, b), stmt[:8], stmt[8:16], m)
            STATS.setdefault("load_s", []).append(time.monotonic() - t)
            with self.cv:
                self.loading = False
                self.cv.notify_all()
        except BaseException as e:
            with self.cv:
                self.err = e
                self.loading = False
                self.saved = None
                self.m, self.active, self.ended = 0, False, True
                self.cv.notify_all()
            STATS.setdefault("load_refused", 0)
            STATS["load_refused"] += 1
            _persist(self, proof=True)

    def wait_for(self, need: int, timeout: float = 900) -> int:
        t0 = time.monotonic()
        with self.cv:
            self.cv.wait_for(lambda: self.m >= need or self.pending == 0, timeout)
            m = self.m
        STATS["waited_s"].append(time.monotonic() - t0)
        return m

def _queue(wallet, hidden: bool = False):
    qq = wallet.__dict__.get("_rc_q")
    if qq is None:
        qq = wallet.__dict__["_rc_q"] = _Queue(wallet.account, hidden)
        qq.saved = None
        _restore(wallet, qq)
    return qq

def _state(qq, proof: bool = True) -> dict:

    with qq.cv:
        sv = getattr(qq, "saved", None)
        st = {"v": 1, "account": qq.account, "hidden": qq.hidden, "m": qq.m, "active": qq.active, "ended": qq.ended,
              "claims": {str(k): list(v) for k, v in qq.claims.items()},
              "todo": [[o, bool(op), list(n)] for o, op, n in qq.todo]}
        if proof:
            st["proof"] = None if sv is None or qq.m == 0 else [-1 if sv[0] is None else sv[0], list(sv[1]), sv[2].hex()]
        return st

_disk_lock = threading.Lock()

def _persist(qq, proof: bool = False) -> None:

    want_proof = proof or getattr(qq, "proof_unsaved", False)
    try:
        with _disk_lock:
            _persist_locked(qq, want_proof)
        qq.unsaved = False
        if want_proof:
            qq.proof_unsaved = False
    except (OSError, ValueError, TypeError) as e:
        qq.unsaved = True
        if want_proof:
            qq.proof_unsaved = True

        k = "write_failed" if isinstance(e, OSError) else "write_fault"
        STATS.setdefault(k, 0)
        STATS[k] += 1
        STATS["write_err"] = f"{type(e).__name__}: {e}"
        if k == "write_fault" and not STATS.get("write_fault_logged"):
            STATS["write_fault_logged"] = True
            import sys
            import traceback
            print("chainhook: the chain state could not be built for writing (N57b); the store goes stale:",
                  file=sys.stderr)
            traceback.print_exception(type(e), e, e.__traceback__, file=sys.stderr)

def _write_whole(path: str, obj) -> None:

    import json
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(obj, f)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    try:
        fd = os.open(os.path.dirname(path) or ".", os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    except OSError:
        pass

def _persist_locked(qq, proof: bool) -> None:
    st = _state(qq, proof)
    if STORE_DIR:
        os.makedirs(STORE_DIR, exist_ok=True)
        base = os.path.join(STORE_DIR, _handle(qq.account))
        if proof:
            _write_whole(base + ".proof.json", {"v": 1, "account": qq.account, "proof": st["proof"]})
        _write_whole(base + ".json", {k: v for k, v in st.items() if k != "proof"})
    if not proof:
        old = DISK.get(qq.account)
        st["proof"] = old.get("proof") if isinstance(old, dict) else None
    DISK[qq.account] = st

def _read_disk(account: str):
    st = DISK.get(account)
    if st is None and STORE_DIR:
        import json
        base = os.path.join(STORE_DIR, _handle(account))
        try:
            with open(base + ".json") as f:
                st = json.load(f)
            try:
                with open(base + ".proof.json") as f:
                    pf = json.load(f)
                st["proof"] = pf.get("proof") if isinstance(pf, dict) and pf.get("account") == account else None
            except (OSError, ValueError):
                st["proof"] = None
        except (OSError, ValueError, TypeError):
            st = None
    return st if isinstance(st, dict) and st.get("v") == 1 and st.get("account") == account else None

def _restore(wallet, qq) -> None:

    st = _read_disk(wallet.account)
    ok = False
    last = getattr(wallet, "last", None)
    pq = last.body.get("pq") if last is not None and isinstance(getattr(last, "body", None), dict) else None

    ended_at_last = last is not None and isinstance(getattr(last, "body", None), dict) and \
        (not isinstance(pq, dict) or pq.get("x") == 1)
    if st is not None:
        try:
            if ended_at_last and not st.get("ended") and (bool(st.get("active")) or int(st["m"]) > 0):
                raise ValueError("store from before the chain ended")
            m = int(st["m"])
            pr = st.get("proof")

            if isinstance(pq, dict) and type(pq.get("c")) is int and m < pq["c"]:
                raise ValueError("stale store")

            if isinstance(pq, dict) and type(pq.get("c")) is int and pq.get("x") is None and \
                    (bool(st.get("active")) or m > 0 or pq["c"] > 0 or _owed_at(last)):
                reach = max([m] + [int(o) + 1 for o, _op, _n in st["todo"]])
                if reach < int(last.body["new_head"]["index"]):
                    raise ValueError("store stale by a payment")
            if m > 0:
                stage = None if pr[0] < 0 else int(pr[0])
                stmt = [int(x) for x in pr[1]]

                seed, end = _own_digests(wallet, m)
                if seed is None or end is None or tuple(stmt[:8]) != tuple(seed) or tuple(stmt[8:16]) != tuple(end):
                    raise ValueError("store not this account's chain")
                qq.saved = (stage, stmt, bytes.fromhex(pr[2]))
            with qq.cv:
                qq.hidden = bool(st.get("hidden"))
                qq.m, qq.active = m, bool(st["active"])
                qq.ended = bool(st.get("ended"))
                qq.claims = {int(k): (int(v[0]), None if v[1] is None else int(v[1])) for k, v in st["claims"].items()}
            if m > 0:
                qq.pending_load, qq.loading = (stage, stmt, bytes.fromhex(pr[2]), m), True
                qq.q.put((None, False, None))
            for o, op, n in st["todo"]:
                qq.put(int(o), bool(op), [int(x) for x in n])
            ok = True
            STATS.setdefault("restored", 0)
            STATS["restored"] += 1
        except Exception:
            ok = False
    if not ok:
        with qq.cv:
            qq.m, qq.active, qq.claims, qq.todo = 0, False, {}, []

        if isinstance(pq, dict) and type(pq.get("c")) is int and (pq["c"] >= 0 or _owed_at(last)):
            qq.ended = True
        if ended_at_last and st is not None:
            qq.ended = True
            STATS.setdefault("stale_after_end", 0)
            STATS["stale_after_end"] += 1

def _own_digests(wallet, m: int):

    own = wallet.__dict__.get("_rc_own")
    if isinstance(own, dict) and own.get("seed") is not None:
        return own["seed"], own["heads"].get(m)
    STATS.setdefault("own_fallback", 0)
    STATS["own_fallback"] += 1
    return SEEDS.get(wallet.account), HEADS.get((wallet.account, m))

def _keep_own(wallet, cert) -> None:

    s = cert.body.get("pq")
    if not isinstance(s, dict) or not isinstance(s.get("s"), list):
        return
    old, new = cert.body["old_head"], cert.body["new_head"]
    own = wallet.__dict__.setdefault("_rc_own", {"seed": None, "heads": {}})
    if old.get("genesis") is True and old.get("index") == 0:
        own["seed"] = tuple(s["s"][:8])
    own["heads"][int(new["index"])] = tuple(s["s"][8:16])
    qq = wallet.__dict__.get("_rc_q")
    low = (qq.m if qq is not None else 0) - 64
    for k in [k for k in own["heads"] if k < low]:
        del own["heads"][k]

def outside(wallet) -> None:

    qq = _queue(wallet)
    with qq.cv:
        if not (qq.active or qq.m > 0 or qq.ended):
            return
        qq.active, qq.m, qq.ended = False, 0, True
        qq.todo = []
    STATS.setdefault("ended_outside", 0)
    STATS["ended_outside"] += 1
    _persist(qq)

def _after_outside(wallet, body) -> bool:

    last = getattr(wallet, "last", None)
    b = getattr(last, "body", None)
    return isinstance(b, dict) and b.get("new_head") == body["old_head"] and not isinstance(b.get("pq"), dict)

def _owed_at(cert) -> bool:

    old = cert.body.get("old_head", {})
    return old.get("genesis") is True and old.get("index") == 0

def claim(wallet, body: dict) -> None:

    qq = _queue(wallet, hook.is_hidden(body))
    old = body["old_head"]["index"]
    if not qq.ended and _after_outside(wallet, body):

        with qq.cv:
            qq.active, qq.m, qq.ended = False, 0, True
            qq.todo = []
        STATS.setdefault("ended_after_outside", 0)
        STATS["ended_after_outside"] += 1
    if qq.ended:
        body["pq"]["c"] = 0
        body["pq"]["x"] = 1
        if progress(wallet.P) is not None:
            body["pq"]["ce"] = _epoch(body)
        STATS.setdefault("ended_open", 0)
        STATS["ended_open"] += 1
        return
    with qq.cv:
        active, m = qq.active, qq.m
    L = lag(wallet.P)
    if active and L is None:
        STATS["waited_s"].append(0.0)
    elif active:
        need = max(old - L, 1)
        if m < need:
            m = qq.wait_for(need)
        if m < need:
            with qq.cv:
                if qq.pending == 0:
                    qq.active, qq.m = False, 0
            m = 0
    E = progress(wallet.P)
    prior = qq.claims.get(old - 1)
    if E is not None and active and prior is not None and 0 < old and m <= prior[0] < old \
            and _epoch(body) - prior[1] > E:

        m = max(m, qq.wait_for(prior[0] + 1))
    m = m if 0 <= m <= old else 0
    body["pq"]["c"] = m
    if E is not None:
        ce = prior[1] if prior is not None and m == prior[0] else _epoch(body)
        body["pq"]["ce"] = ce
        with qq.cv:
            qq.claims[old] = (m, ce)
            for k in [k for k in qq.claims if k < old - 8]:
                del qq.claims[k]
    _persist(qq)

def step(wallet, cert, nums: list) -> None:

    old = cert.body["old_head"]
    opening = old.get("genesis") is True and old.get("index") == 0
    _keep_own(wallet, cert)
    qq = _queue(wallet, hook.is_hidden(cert.body))
    qq.put(old["index"], opening, list(nums))

    _persist(qq)

def check(P, cert) -> "str | None":

    body = cert.body
    s = body["pq"]
    m = s.get("c")
    if type(m) is not int or m < 0 or m > body["old_head"]["index"]:
        return "a malformed chain claim (recursive_proof)"
    x = s.get("x")
    if x is not None and not (x == 1 and type(x) is int and m == 0):
        return "a malformed open end of the chain (recursive_proof)"
    prev = getattr(cert, "prev", None)
    old = body["old_head"]
    linked = prev is not None and prev.body.get("new_head") == old
    pq_prev = prev.body.get("pq") if linked else None

    if isinstance(pq_prev, dict) and pq_prev.get("x") == 1 and x is None:
        return "the open end of the chain dropped (recursive_proof, D55b)"
    if linked and not isinstance(pq_prev, dict) and m > 0:
        return "a chain claim right after a body outside the leaf (recursive_proof, D55b)"

    if linked and not isinstance(pq_prev, dict) and x != 1:
        return "no open end right after a body outside the leaf (recursive_proof, D57a)"
    if isinstance(pq_prev, dict):
        mp = pq_prev.get("c", 0)
        mp = mp if type(mp) is int else 0
        prev_open = prev.body["old_head"].get("genesis") is True and prev.body["old_head"].get("index") == 0
        L = lag(P)
        if x == 1:
            pass
        elif L is None:
            if m < mp:
                return "the chain proof is dropped or goes back (recursive_proof)"
        elif mp > 0 or prev_open:
            if m < max(mp, 1):
                return "the chain proof is dropped or goes back (recursive_proof)"
            if old["index"] - m > L:
                return "the chain proof lags the head by more than the lag (recursive_proof)"
        elif m > 0:

            return "a chain claim after a body that owed none (recursive_proof, D57a)"
    acct = old["account"]
    why = _progress_why(P, body, s, pq_prev, m, acct)
    if why:
        return why
    if m > 0 and acct in ENDS and ENDS[acct][0] < old["index"]:

        return "a chain claim after the account's chain ended (recursive_proof, D16b)"
    if m == 0:
        return None
    seed, end = SEEDS.get(acct), HEADS.get((acct, m))
    if seed is None or end is None:
        return "no seed or head digest for the chain claim (recursive_proof)"
    c = CHAINS.get((acct, m))
    if c is None:
        return "no chain proof to the claimed head (recursive_proof)"
    t = time.monotonic()
    try:
        proc("checker", hook.is_hidden(body)).check(c, list(seed), list(end), m)
    except PqError:
        STATS["refused"] += 1
        return "the chain proof does not check (recursive_proof)"
    finally:
        STATS["check_s"].append(time.monotonic() - t)
    STATS["checked"] += 1
    return None

def _progress_why(P, body, s, pq_prev, m, acct) -> "str | None":

    E = progress(P)
    if E is None:
        return "a claim epoch where the rules have none (recursive_progress)" if "ce" in s else None
    ce, ep = s.get("ce"), _epoch(body)
    if type(ce) is not int or ce < 0 or ce > ep:
        return "a malformed or missing claim epoch (recursive_progress)"
    if s.get("x") == 1:
        return None
    mp = pq_prev.get("c") if isinstance(pq_prev, dict) else None
    cep = pq_prev.get("ce") if isinstance(pq_prev, dict) else None
    if type(mp) is int and type(cep) is int and m == mp:
        if ce != cep:
            return "the claim epoch moved without the claim rising (recursive_progress)"
    elif ce != ep:
        return "the claim rose but its epoch is not the payment's (recursive_progress)"
    old_i = body["old_head"]["index"]
    ended = acct in ENDS and ENDS[acct][0] < old_i

    if m < old_i and not (m == 0 and (ended or acct not in SEEDS)) and ep - ce > E:
        return f"the chain claim has not risen for more than {E} epochs (recursive_progress)"
    return None

def commit(P, cert) -> None:

    body = cert.body
    s = body.get("pq")
    if not isinstance(s, dict):

        old = body.get("old_head", {})
        acct = old.get("account")
        with _lock:
            if acct in SEEDS and acct not in ENDS and type(old.get("index")) is int:
                ENDS[acct] = (old["index"], hook.hidden_scope_why(P, body, getattr(cert, "prev", None),
                                                                  list(getattr(cert, "folds", None) or []))
                              if hook.is_hidden(body) else hook.scope_why(P, body))
        return
    old, new = body["old_head"], body["new_head"]
    if s.get("x") == 1:
        with _lock:
            if old.get("account") in SEEDS and old.get("account") not in ENDS:
                ENDS[old["account"]] = (old["index"], "ended openly by its payer (section 54)")
    with _lock:
        if old.get("genesis") is True and old.get("index") == 0:
            SEEDS.setdefault(old["account"], tuple(s["s"][:8]))
        HEADS[(new["account"], new["index"])] = tuple(s["s"][8:16])
