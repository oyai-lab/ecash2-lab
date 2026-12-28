"""Protocol Lab kernel — pl3, kernel revision k15.

Three things and nothing else:
  1. Mode: the ladder 1, 1.5, 2, 2.5 and the transition rule.
  2. Role: the contract every protocol role (eCash 2 node, control,
     wallet) satisfies to be placed and driven by the kernel.
  3. Evidence: a hash-chained event log so a run's recorded control actions can be audited.

Invariants the tests check:
  I1  Transitions move one rung at a time, up or down.
  I3  Simulated state (mode 1, 1.5) is never promoted to real state
      (mode 2 and up). On a crossing from simulated to real placement the
      kernel saves its simulated epoch and starts the real epoch at zero; on
      the descent it restores the saved epoch (k4). The kernel restores only
      its epoch: each role implements its own store. The bundled eCash 2
      roles keep their simulated store and meet I3; the demo
      CounterRole is a lifecycle and authority stand-in and resets its count
      at every start.
  I4  Every rung runs the same role code under the same Placement and Context
      contracts; Placement values, storage and transport vary by mode.
  I5  Every state change appends exactly one Evidence record whose hash
      commits to the previous record; every refused control action (an illegal
      transition)
      appends exactly one refusal record. A transition or recover() whose
      role stop or start fails appends one transition_failed or
      recovery_failed record naming the phase ("stop" or "start"), the
      failed instance and the instances started before it, which the kernel
      records itself (k11). While the kernel is degraded
      (k4), every heartbeat and every transition request is refused with one
      refusal record, a request for the current mode included (k5); only
      recover() acts. While a heartbeat is in progress, transition() and
      recover() are refused with one refusal record (k6). A heartbeat appends
      its epoch record whatever its work returns (k6), and whatever its work's
      metadata or its roles' replies hold; a heartbeat whose source is not a
      short exact str is refused before any effect (k7; exact str since k12).
      A record, once appended, cannot be changed through any object the kernel
      hands out (bodies are fresh copies; Evidence values are frozen).
  I7  A role advances only under a Dispatch the kernel issued for the
      current heartbeat, and starts only under the Placement the kernel
      issued for it, from a Context of the kernel that first started it:
      a role is owned by one kernel for its lifetime. A Dispatch is valid
      only in the mode and placement generation it was issued in. (Added in
      k2; owner binding in k3; generation binding in k6.)

"""
from __future__ import annotations
import hashlib, json, time
from dataclasses import dataclass, asdict
from enum import Enum
from types import MappingProxyType
from typing import Callable, Dict, List, Optional, Protocol, Sequence


# ----------------------------------------------------------------- modes

class Mode(Enum):
    M1   = "1"     # one process
    M1_5 = "1.5"   # several processes, one box, simulated hosts
    M2   = "2"     # several hosts, one process each
    M2_5 = "2.5"   # several hosts, several processes each

LADDER: Sequence[Mode] = (Mode.M1, Mode.M1_5, Mode.M2, Mode.M2_5)

def is_simulated(m: Mode) -> bool:
    return m in (Mode.M1, Mode.M1_5)

def rung(m: Mode) -> int:
    return LADDER.index(m)


# ------------------------------------------------------------ evidence

def _canon(body) -> str:
    return json.dumps(body, sort_keys=True, separators=(",", ":"), default=str)

SUMMARY_LIMIT = 1024 * 1024    # bytes of canonical JSON an epoch summary may take (k6)

SOURCE_LIMIT = 100             # characters of a heartbeat source (k7)

_TYPE_NAME = type.__dict__["__name__"]     # the built-in descriptor; a metaclass cannot intercept it (k14 G158)

def _tname(x) -> str:
    """The name of type(x), read through the built-in descriptor and never raising (k14 G158)."""
    try:
        n = _TYPE_NAME.__get__(type(x), type)
        return n if type(n) is str else "object"
    except BaseException:
        return "object"

def _text(x) -> str:
    """str(x), bounded, and never raising (k7)."""
    try:
        s = x if isinstance(x, str) else str(x)
        return s[:200] if isinstance(s, str) else _tname(x)[:200]
    except BaseException:                      # k10 G89: an interruption here cannot skip a record
        return _tname(x)[:200]

def _label(work) -> str:
    """The work's name for its epoch record, or "work"; never raises (k7 F3)."""
    try:                                       # k11 G103: lookup, check and slice all inside the guard
        name = getattr(work, "__name__", "work")
        return str.__str__(name)[:100] if isinstance(name, str) and str.__len__(name) else "work"
    except BaseException:                      # k10 G89
        return "work"

def _err(e: BaseException) -> str:
    """A short description of an exception that cannot itself raise (k6)."""
    try:
        return f"{_tname(e)}: {e}"[:200]
    except BaseException:                      # k10 G89: an interruption here cannot skip a record
        return _tname(e)[:200]

@dataclass(frozen=True)
class Evidence:
    seq: int
    prev: str
    kind: str
    body_json: str        # the body as canonical JSON; the digest commits to these bytes
    ts: float

    @property
    def body(self) -> Dict:
        """A fresh copy of the body; mutating it changes nothing in the log."""
        return json.loads(self.body_json) if isinstance(self.body_json, str) else json.loads(_canon(self.body_json))

    @property
    def digest(self) -> str:
        h = hashlib.sha256()
        h.update(json.dumps({"seq": self.seq, "prev": self.prev, "kind": self.kind,
                             "body": self.body_json, "ts": self.ts}, sort_keys=True, default=str).encode())
        return h.hexdigest()

class EvidenceLog:
    GENESIS = "0" * 64
    def __init__(self, clock: Callable[[], float] = time.time):
        self._items: List[Evidence] = []
        self._clock = clock
    def append(self, kind: str, body: Dict) -> Evidence:
        prev = self._items[-1].digest if self._items else self.GENESIS
        e = Evidence(len(self._items), prev, kind, _canon(body), self._clock())
        self._items.append(e)
        return e
    def verify(self, head: Optional[str] = None) -> bool:
        """Chain consistency: every record commits to its predecessor. With a
        trusted `head` (saved earlier by the auditor) also authenticity of the
        tail: the last digest must equal it. Without a head, a rewritten tail
        that re-links itself is not detectable; that is what the head is for."""
        prev = self.GENESIS
        for i, e in enumerate(self._items):
            if e.seq != i or e.prev != prev:
                return False
            prev = e.digest
        return head is None or prev == head
    def __len__(self): return len(self._items)
    def __iter__(self): return iter(self._items)
    @property
    def head(self) -> str:
        return self._items[-1].digest if self._items else self.GENESIS


class EvidenceView:
    """What Kernel.log hands out (k9 SC5): the evidence log to read and verify,
    without append. `_items` stays reachable, as on the log itself, so that an
    auditor's tamper test can rewrite records at rest (B.1 allows that; verify()
    with a saved head detects it)."""
    __slots__ = ("_EvidenceView__log",)
    def __init__(self, log: EvidenceLog):
        object.__setattr__(self, "_EvidenceView__log", log)
    def __len__(self): return len(self.__log)
    def __iter__(self): return iter(self.__log)
    def verify(self, head: Optional[str] = None) -> bool:
        return self.__log.verify(head)
    @property
    def head(self) -> str:
        return self.__log.head
    @property
    def _items(self):
        return self.__log._items
    @_items.setter
    def _items(self, items):
        self.__log._items = items


# --------------------------------------------------------------- roles

@dataclass(frozen=True)
class Placement:
    """Where a role instance lives. Same shape in every mode (I4)."""
    role: str
    instance: str
    host: str
    process: str
    simulated: bool

@dataclass(frozen=True)
class Dispatch:
    """The kernel's authority for one heartbeat. Issued by heartbeat(), open
    while the roles step, closed after. A role steps only under the open one."""
    epoch: int
    mode: str
    source: str
    seq: int
    generation: int = 0      # the placement generation the Dispatch was issued in (k6)

class Context(Protocol):
    """What the kernel hands every role at start (the same in every mode, I4)."""
    def now(self) -> float: ...
    def issued(self, placement: Placement) -> bool: ...          # did this kernel issue that placement, now
    def authorized(self, dispatch: Optional[Dispatch], epoch: int) -> bool: ...   # is that the open dispatch
    def same_kernel(self, other: object) -> bool: ...            # is `other` a Context of this same kernel
    @property
    def instance(self) -> str: ...                               # the role instance this Context speaks for (I7)

Clock = Context   # pl3 r2 name, kept

class Role(Protocol):
    """Contract every protocol role satisfies. A role may also expose a
    read-only `running` property (k9 F4); Kernel.liveness() reports it."""
    name: str
    def start(self, placement: Placement, ctx: Context) -> None: ...
    def step(self, epoch: int, dispatch: Optional[Dispatch] = None) -> Dict: ...   # one heartbeat; sanitised summary
    def snapshot(self) -> Dict: ...                  # sanitised state, no keys
    def stop(self) -> None: ...

@dataclass
class RoleSpec:
    role: str
    instance: str
    factory: Callable[[], Role]


# ------------------------------------------------------------ kernel

class TransitionError(Exception): pass
class AuthorityError(Exception): pass
class DegradedError(Exception):
    """The kernel is degraded after a failed lifecycle stop or start; recover() first (k12 G136)."""

class StepError(Exception):
    """A heartbeat whose role steps, work, replies, summary or record handling
    reported an ordinary failure. The epoch record is already in the log (I5)
    when this is raised; .failed names the failed roles or processing stages.
    Interruptions are journaled and re-raised unchanged."""
    def __init__(self, epoch: int, failed: Dict[str, str]):
        super().__init__(f"epoch {epoch}: step failed for {sorted(failed)}")
        self.epoch, self.failed = epoch, dict(failed)

class _KernelContext:
    """The Context the kernel hands each role (one object per role start)."""
    def __init__(self, kernel: "Kernel", instance: str):
        self._k, self._instance = kernel, instance
    def now(self) -> float:
        return self._k._clock()
    def issued(self, placement: Placement) -> bool:
        return self._k.placements.get(self._instance) == placement
    def authorized(self, dispatch: Optional[Dispatch], epoch) -> bool:
        d = self._k._open
        try:
            return (d is not None and dispatch is d and type(epoch) is int and epoch == d.epoch   # k11 G104
                    and d.mode == self._k.mode.value and d.generation == self._k._generation)   # k6
        except (TypeError, ValueError):
            return False
    def same_kernel(self, other: object) -> bool:
        return isinstance(other, _KernelContext) and other._k is self._k
    @property
    def instance(self) -> str:
        return self._instance


def is_kernel_context(ctx: object) -> bool:
    """True for a Context the kernel made. A role checks this before trusting
    issued()/authorized()/same_kernel(); any other object is refused."""
    return isinstance(ctx, _KernelContext)


class Kernel:
    def __init__(self, specs: Sequence[RoleSpec], hosts: Sequence[str],
                 clock: Callable[[], float] = time.time):
        self._mode = Mode.M1
        self._epoch = 0
        self._log = EvidenceLog(clock)
        self._clock = clock
        self._specs = self._checked_specs(specs)  # k11 G102: before anything starts
        self._hosts = list(hosts) or ["local"]
        self._roles: Dict[str, Role] = {}
        self._placements: Dict[str, Placement] = {}
        self._open: Optional[Dispatch] = None     # the dispatch of the heartbeat in progress, else None
        self._dispatches = 0
        self._sim_epoch = 0                         # the simulated epoch, kept while placements are real (I3, k4)
        self._generation = 0                        # placements issued so far; a Dispatch is valid in one (k6)
        self._degraded = False                       # a transition's start failed; recover() before anything else
        self._failure = (None, None, [])            # k11 G101: (phase, instance, started before) of a lifecycle failure
        self._place_and_start()
        self._log.append("boot", {"mode": self._mode.value})

    # --- read-only state (k8): the kernel's own fields are changed only by its methods
    @property
    def mode(self) -> "Mode":
        return self._mode
    @property
    def epoch(self) -> int:
        return self._epoch
    @property
    def degraded(self) -> bool:
        return self._degraded
    @property
    def log(self) -> "EvidenceView":
        """A read-only view of the evidence log (k9 SC5)."""
        return EvidenceView(self._log)
    @property
    def roles(self):
        return MappingProxyType(self._roles)
    @property
    def placements(self):
        return MappingProxyType(self._placements)

    @staticmethod
    def _checked_specs(specs) -> List[RoleSpec]:
        """k11 G102: every spec a RoleSpec whose role and instance are exact, non-empty
        str, every instance once; the kernel keeps its own copies."""
        out: List[RoleSpec] = []
        seen = set()
        for s in list(specs):
            if not isinstance(s, RoleSpec):
                raise TypeError("every spec must be a RoleSpec")
            role, instance, factory = s.role, s.instance, s.factory
            if type(role) is not str or type(instance) is not str:
                raise TypeError("RoleSpec role and instance must be exact str")
            if not role or not instance:
                raise ValueError("RoleSpec role and instance must be non-empty")
            if instance in seen:
                raise ValueError(f"duplicate RoleSpec instance {instance[:100]!r}")
            seen.add(instance)
            out.append(RoleSpec(role, instance, factory))
        return out

    # placement per mode
    def _placement(self, spec: RoleSpec, i: int) -> Placement:
        sim = is_simulated(self._mode)
        if self._mode == Mode.M1:
            host, proc = "local", "p0"
        elif self._mode == Mode.M1_5:
            host, proc = f"simhost{i % max(1,len(self._hosts))}", f"p{i}"
        elif self._mode == Mode.M2:
            host, proc = self._hosts[i % len(self._hosts)], "p0"
        else:
            host, proc = self._hosts[i % len(self._hosts)], f"p{i // len(self._hosts)}"
        return Placement(spec.role, spec.instance, host, proc, sim)

    def _place_and_start(self):
        """Stop every role, issue the placements for the current mode, start every role.
        On a failure the roles started so far stay started and the exception propagates
        unchanged; the kernel's own note self._failure (phase, failed instance, instances
        started before it) is what the caller journals (k11 G101)."""
        for inst, r in list(self._roles.items()):
            self._failure = ("stop", inst, [])                             # k11 G101: noted before the call
            r.stop()
        self._failure = (None, None, [])
        self._roles.clear(); self._placements.clear()
        self._generation += 1
        for i, spec in enumerate(self._specs):
            self._placements[spec.instance] = self._placement(spec, i)     # issued before the role starts (I7)
        for spec in self._specs:
            self._failure = ("start", spec.instance, sorted(self._roles))  # k11 G101: noted before factory and start
            role = spec.factory()
            role.start(self._placements[spec.instance], _KernelContext(self, spec.instance))
            self._roles[spec.instance] = role
        self._failure = (None, None, [])

    def _failure_detail(self) -> Dict:
        phase, inst, before = self._failure
        return {"phase": phase, "failed_instance": inst, "started_before_failure": list(before)}

    def _refuse(self, what: str, reason: str, **detail) -> None:
        self._log.append("refused", {"what": what, "reason": reason, "mode": self._mode.value,
                                    "epoch": self._epoch, **detail})

    # transitions (I1, I3)
    def transition(self, target: Mode) -> None:
        if not isinstance(target, Mode):                         # k10 G93: malformed arguments are refused with a record
            self._refuse("transition", "target must be a Mode", target_type=_tname(target)[:100])
            raise TypeError("transition target must be a Mode")
        if self._open is not None:                              # k6 F3: no lifecycle change inside a heartbeat
            self._refuse("transition", "a heartbeat is in progress", target=target.value)
            raise TransitionError("a heartbeat is in progress")
        if self._degraded:                                        # k5 F1: before the same-mode no-op (I5)
            self._refuse("transition", "kernel degraded after a failed lifecycle stop or start; recover() first", target=target.value)
            raise DegradedError("kernel degraded after a failed lifecycle stop or start; recover() first")
        if target == self._mode:
            return
        if abs(rung(target) - rung(self._mode)) != 1:
            self._refuse("transition", "one rung at a time", target=target.value)
            raise TransitionError(f"one rung at a time: {self._mode.value} -> {target.value}")
        crossing_real = is_simulated(self._mode) and not is_simulated(target)
        crossing_sim = not is_simulated(self._mode) and is_simulated(target)
        prev = self._mode
        by = "control"
        self._mode = target
        if crossing_real:
            self._sim_epoch = self._epoch
            self._epoch = 0                         # I3: real state starts empty
        elif crossing_sim:
            self._epoch = self._sim_epoch           # I3: back to the simulated state and its epoch
        try:
            self._place_and_start()
        except BaseException as e:                 # S2: journal the partial transition, stay in the target mode
            self._degraded = True                  # k9 F2: an interruption is journaled too, then re-raised unchanged
            self._log.append("transition_failed", {"from": prev.value, "to": target.value, "by": by,
                                                  "reset_state": crossing_real, "epoch": self._epoch,
                                                  **self._failure_detail(),          # k11 G101: the kernel's own note
                                                  "error": _err(e)})
            if not isinstance(e, Exception):
                raise
            raise TransitionError(f"transition {prev.value} -> {target.value} failed ({self._failure[0]} of "   # k12 G136
                                  f"{self._failure[1]}); kernel degraded") from e
        body = {"from": prev.value, "to": target.value, "reset_state": crossing_real, "by": by}
        if crossing_real:
            body["epoch_saved"] = self._sim_epoch   # k13 G150: the climb records the simulated epoch it saved
        if crossing_sim:
            body["epoch_restored"] = self._epoch
        self._log.append("transition", body)

    def recover(self) -> None:
        """Retry the stop and start of every role in the current mode after a failed lifecycle stop or start."""
        if self._open is not None:                              # k6 F3
            self._refuse("recover", "a heartbeat is in progress")
            raise TransitionError("a heartbeat is in progress")
        if not self._degraded:                                  # k9 SC4
            self._refuse("recover", "kernel is not degraded")
            raise TransitionError("kernel is not degraded")
        try:
            self._place_and_start()
        except BaseException as e:                 # k9 F2: an interruption is journaled, then re-raised
            self._log.append("recovery_failed", {"mode": self._mode.value, "epoch": self._epoch,
                                                **self._failure_detail(),           # k11 G101
                                                "error": _err(e)})
            raise
        self._degraded = False
        self._log.append("recovered", {"mode": self._mode.value, "epoch": self._epoch})

    # heartbeat (I5, I7)
    def heartbeat(self, source: str = "control", work: Optional[Callable[[Dispatch], Dict]] = None) -> Optional[Dict]:
        """Fire the next epoch. Without `work`: every role steps under the open
        Dispatch. With `work`: the kernel opens the Dispatch, calls work(dispatch)
        and logs the dict it returns as the epoch's summary (laboratory work that
        applies the epoch itself, such as a payment, runs this way, so the
        epoch it applies is one the kernel issued). Either way, under AS5 and the
        role and callback contracts, each opened Dispatch gets one epoch record and
        a copy of the summary is returned. Ordinary failures raise StepError after
        the record; interruptions are re-raised unchanged after the record
       . k7: the record's envelope (source, work label) is
        checked before any effect; work must return a dict."""
        if type(source) is not str or not 0 < len(source) <= SOURCE_LIMIT:    # k7 F3; k12 G133: exact str
            self._refuse("heartbeat", f"source must be a string of 1 to {SOURCE_LIMIT} characters",
                         source_type=_tname(source)[:100])
            raise TypeError(f"heartbeat source must be a string of 1 to {SOURCE_LIMIT} characters")
        label = _label(work) if work is not None else None                       # k7 F3: cannot raise
        if self._degraded:
            self._refuse("heartbeat", "kernel degraded after a failed lifecycle stop or start; recover() first", source=source)
            raise DegradedError("kernel degraded after a failed lifecycle stop or start; recover() first")
        if self._open is not None:
            self._refuse("heartbeat", "a dispatch is already open", source=source)
            raise AuthorityError("a dispatch is already open")
        self._epoch += 1
        self._dispatches += 1
        issued = Dispatch(self._epoch, self._mode.value, source, self._dispatches, self._generation)
        self._open = issued
        out: Dict[str, Dict] = {}
        failed: Dict[str, str] = {}
        interrupted: Optional[BaseException] = None   # k9 F2: re-raised after the record
        try:
            if work is None:
                for inst, r in self._roles.items():
                    try:
                        out[inst] = r.step(self._epoch, self._open)
                    except Exception as e:                       # F08: journal, do not lose the record
                        failed[inst] = _err(e)
                        out[inst] = {"step_failed": True, "error": failed[inst]}
                        continue
                    except BaseException as e:                   # k9 F2: an interruption stops the stepping
                        failed[inst] = "interrupted: " + _err(e)
                        out[inst] = {"step_interrupted": True, "error": failed[inst]}
                        interrupted = e
                        break
                    try:
                        if isinstance(out[inst], dict) and out[inst].get("ok") is False:   # S1: a refused step failed
                            failed[inst] = "step refused: " + _text(out[inst].get("error"))
                    except Exception as e:                       # k7 F3: classifying a reply cannot lose the record
                        failed[inst] = "step reply unreadable: " + _err(e)
                    except BaseException as e:                   # k9 F2
                        failed[inst] = "interrupted: " + _err(e)
                        out[inst] = {"step_interrupted": True, "error": failed[inst]}
                        interrupted = e
                        break
            else:
                try:
                    result = work(self._open)
                    if not isinstance(result, dict):                # k7 F4: the contract is a dict, nothing coerced
                        failed["work"] = "work returned " + _tname(result)[:100] + ", not a dict"
                        out = {"work_failed": True, "error": failed["work"]}
                    else:
                        out = dict(result)
                except Exception as e:
                    failed["work"] = _err(e)
                    out = {"work_failed": True, "error": failed["work"]}
                except BaseException as e:                   # k9 F2: journaled, then re-raised unchanged
                    failed["work"] = "interrupted: " + _err(e)
                    out = {"work_interrupted": True, "error": failed["work"]}
                    interrupted = e
        finally:
            self._open = None
        try:                                      # k6 F2: the record is written whatever the summary holds
            summary_json = _canon(out)
            if len(summary_json.encode()) > SUMMARY_LIMIT:
                raise ValueError(f"summary exceeds {SUMMARY_LIMIT} bytes")
            summary = json.loads(summary_json)
        except BaseException as e:                # k9 SC1: an interruption here is recorded too
            failed["summary"] = "summary not recordable: " + ("" if isinstance(e, Exception) else "interrupted: ") + _err(e)
            summary = {"summary_unrecordable": True, "error": failed["summary"]}
            if not isinstance(e, Exception) and interrupted is None:
                interrupted = e
        body = {"epoch": issued.epoch, "mode": issued.mode, "source": issued.source, "dispatch": issued.seq,
                "generation": issued.generation, "summary": summary}
        if label is not None:
            body["work"] = label
        if failed:
            body["failed"] = sorted(failed)
        try:
            self._log.append("epoch", body)
        except Exception as e:                    # k7 F3: the fixed envelope, which is always recordable
            failed["record"] = "record not writable: " + _err(e)
            self._log.append("epoch", {"epoch": issued.epoch, "mode": issued.mode, "source": issued.source,
                                      "dispatch": issued.seq, "generation": issued.generation,
                                      "summary": {"record_unwritable": True, "error": failed["record"]},
                                      "failed": sorted(failed)})
        if interrupted is not None:              # k9 F2: the interruption itself, after the record
            raise interrupted
        if failed:
            raise StepError(issued.epoch, failed)
        return json.loads(_canon(summary))        # a copy; the logged record is not reachable through it

    def liveness(self) -> Dict:
        """Which roles say they are running (k9 F4). degraded is only the recovery
        flag (a start failed; recover() first); it does not say that every role or
        listener is up. Each role's optional `running` property answers that:
        True, False, or None for a role that does not expose it."""
        roles: Dict[str, Optional[bool]] = {}
        for inst, r in self._roles.items():
            try:
                v = getattr(r, "running", None)
                roles[inst] = None if v is None else bool(v)
            except Exception:
                roles[inst] = False
        return {"mode": self._mode.value, "degraded": self._degraded, "roles": roles}

    def snapshot(self) -> Dict:
        return {"mode": self._mode.value, "epoch": self._epoch, "degraded": self._degraded,
                "placements": {k: asdict(v) for k, v in self._placements.items()},   # detached (F06)
                "roles": {k: json.loads(_canon(r.snapshot())) for k, r in self._roles.items()},
                "evidence_head": self._log.head}
