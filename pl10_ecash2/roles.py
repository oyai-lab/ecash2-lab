"""pl10 roles: eCash 2 nodes, control and a wallet behind the kernel's Role contract.

Placement decides where a node's seat lives (the kernel's own placement, unchanged):
  mode 1    host "local", process "p0" for every role: one NodeService object in this process holds every seat,
            reached through InprocLink (the same requests, copied through pickle). Silence is eCash 2's own stub,
            Checker.behavior = "silent" (set through the node, op set_behavior).
  mode 1.5  host simhost<i>, process p<i>: every node role its own OS process (python3 -m pl10_ecash2.node), TCP on
            127.0.0.1. Silence: SIGKILL that process.
  mode 2    host hosts[i % H], process p0: one OS process per simulated host, holding every seat placed there.
  mode 2.5  host hosts[i % H], process p<i // H>: several OS processes per simulated host.
  Silence in 2 and 2.5: the host's network is cut: each of its processes is told "cut" and from then on accepts
  connections and never answers (a firewall dropping the host's packets); every caller times out.
Control and the wallet run in the test's own process in every mode (their Placement is recorded, not realised).

Every role checks, that its Context is the kernel's, that the kernel issued its Placement,
that the Context speaks for it, and that a later start comes from the same kernel; a step needs the open Dispatch.
A pl10 role starts a fresh eCash 2 network at every placement: nothing is carried across a transition (fresh keys,
fresh memory, a fresh roster), so simulated state never reaches a real rung (kernel I3) and nothing comes back down.
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Dict, Optional

import pl10_ecash2                                     # noqa: F401
from ecash2.core import Params
from protocol_lab.kernel import AuthorityError, RoleSpec, is_kernel_context

from .control import Control
from .node import NodeService
from .wire import INPROC, LinkDown, link_for

ROOT = Path(__file__).resolve().parents[1]


def lab_params(**over) -> Params:
    """The lab's eCash 2 parameters (ASSUMED, chosen for a 16-seat lab that runs in seconds): n = m = 5 signer
    places (no spare, so one silent place stalls a payment), v = 4 verifier places, u = 3 approvals; strike on, 8
    witnesses drawn, 5 needed (a majority of the draw, as eCash 2's 251 of 500), cap 2, no gap, a 0.2 s ping window;
    stage one off (no Guy Fawkes chains in this lab; F3 makes a stage-one payment unstrikable anyway); a 1.0 s call
    timeout, 0.4 s query timeout. Every other parameter is eCash 2's default."""
    kw = dict(n=5, m=5, v=4, u=3, strike=True, strike_draw=8, strike_need=5, strike_cap=2, strike_gap=0.0,
              strike_window=0.2, stage1_floor=None, call_timeout=1.0, query_timeout=0.4)
    kw.update(over)
    return Params(**kw)


class Pl10Run:
    """The run context of one kernel's pl10 roles: the run key, the run directory, the node services or processes
    by (host, process), and which seat lives where."""

    def __init__(self, seats: int = 16, P: Optional[Params] = None, ping_timeout: float = 0.6,
                 durable_book: bool = False, remote: Optional[Dict[str, tuple]] = None,
                 group: int = 1):
        # remote: host label -> (agent ip, agent port) of a host agent (hostagent.py) on another
        # machine; that host's nodes start there and are reached through the agent. The run key then comes from
        # PL10_RUN_KEY (hex), the key the agents were started with.
        self.remote = dict(remote or {})
        # group: G seats share one node process on a remote host (virtual nodes), so 1,000 seats fit
        # machines of 2 GB; with remote hosts, mode 1.5's simulated hosts are placed on the real ones too.
        self.group = max(1, int(group))
        self.key = bytes.fromhex(os.environ["PL10_RUN_KEY"]) if self.remote else os.urandom(32)
        self.P = P or lab_params()
        self.seats = [f"s{i:05d}" for i in range(seats)]
        self.node_seat = {f"node-{i:02d}": s for i, s in enumerate(self.seats)}
        self.ping_timeout = ping_timeout
        self.durable_book = durable_book
        self._tmp = tempfile.TemporaryDirectory(prefix="pl10-")
        self.root = Path(self._tmp.name)
        self.procs: Dict[tuple, dict] = {}        # (host, process) -> {kind, addr, popen|svc, seats, host, dir}
        self.where: Dict[str, tuple] = {}         # seat -> (host, process)
        self.homes: Dict[str, tuple] = {}         # seat -> address, once its node is ready
        self.control: Optional[Control] = None
        self.wallet_role = None
        self._count = 0
        self._owner = None

    # ------------------------------------------------------------------ ownership
    def own(self, ctx):
        if self._owner is None:
            self._owner = ctx
        elif not self._owner.same_kernel(ctx):
            raise AuthorityError("this Pl10Run is owned by another kernel")

    # ------------------------------------------------------------------ nodes
    def proc_key(self, placement):
        if placement.simulated and placement.host == "local" and placement.process == "p0":
            return ("local", "p0")
        host, proc = placement.host, placement.process
        per = self.group                                # mode 2.5: process p{i // hosts}, so G seats a group
        if self.remote and host.startswith("simhost") and host[7:].isdigit():
            hs = sorted(self.remote)
            host = hs[int(host[7:]) % len(hs)]
            per = self.group * len(hs)                  # mode 1.5: process p{i}; the same G seats a group per host
        if host in self.remote and self.group > 1 and proc[:1] == "p" and proc[1:].isdigit():
            proc = f"g{int(proc[1:]) // per}"
        return (host, proc)

    def place(self, seat: str, placement) -> None:
        """Note where the seat lives; start its node (process) if it has none yet. Readiness is awaited later, all
        nodes at once (ready_all), so a rung's processes start in parallel."""
        k = self.proc_key(placement)
        p = self.procs.get(k)
        if p is None:
            self._count += 1
            name = f"n{self._count:03d}-{k[0]}-{k[1]}"
            d = self.root / name
            d.mkdir(parents=True, exist_ok=True)
            if k[0] in self.remote:
                p = {"kind": "remote", "addr": None, "agent": tuple(self.remote[k[0]])}
            elif k == ("local", "p0"):
                sid = f"{id(self):x}-{name}"
                svc = NodeService(name, self.key, str(d))
                INPROC[sid] = svc
                p = {"kind": "inproc", "addr": ("inproc", sid), "svc": svc, "sid": sid}
            else:
                env = dict(os.environ, PL10_RUN_KEY=self.key.hex(), PYTHONPATH=str(ROOT))
                err = open(d / "stderr.log", "wb")
                pop = subprocess.Popen([sys.executable, "-m", "pl10_ecash2.node", "127.0.0.1", name, str(d)],
                                       cwd=str(ROOT), env=env, stdout=subprocess.PIPE, stderr=err)
                p = {"kind": "process", "addr": None, "popen": pop, "err": err}
            p.update(seats=set(), host=k[0], process=k[1], dir=d, name=name, cut=False, inited=set())
            self.procs[k] = p
        p["seats"].add(seat)
        self.where[seat] = k

    def ready_all(self, timeout: float = 30.0) -> None:
        """Wait for every node process to listen, then make each seat in its node (op init)."""
        def wait(p):
            line = p["popen"].stdout.readline().decode().split()
            if len(line) == 2 and line[0] == "ready":
                p["addr"] = ("tcp", "127.0.0.1", int(line[1]))
        ts = []
        for p in self.procs.values():
            if p["kind"] == "process" and p["addr"] is None:
                t = threading.Thread(target=wait, args=(p,), daemon=True)
                t.start()
                ts.append((t, p))
        by_agent: Dict[tuple, list] = {}
        for p in self.procs.values():
            if p["kind"] == "remote" and p["addr"] is None:
                by_agent.setdefault(p["agent"], []).append(p)
        errs = []

        def spawn(ag, ps):
            try:
                got = agent_call(ag, self.key, ("spawn", [p["name"] for p in ps]), max(timeout, 120.0))
                for p in ps:
                    p["addr"] = tuple(got[p["name"]])
            except Exception as e:
                errs.append(f"{ag}: {e}")
        for ag, ps in by_agent.items():
            t = threading.Thread(target=spawn, args=(ag, ps), daemon=True)
            t.start()
            ts.append((t, None))
        end = time.monotonic() + max(timeout, 130.0 if by_agent else timeout)
        for t, p in ts:
            t.join(max(0.0, end - time.monotonic()))
            if p is not None and p["addr"] is None:
                raise RuntimeError(f"node {p['name']} did not start (see {p['dir']}/stderr.log)")
        if errs or any(p["kind"] == "remote" and p["addr"] is None for p in self.procs.values()):
            raise RuntimeError(f"remote nodes did not start: {errs[:3]}")
        pkw = {f: getattr(self.P, f) for f in self.P.__dataclass_fields__}

        def init(p):
            todo = sorted(p["seats"] - p["inited"])
            if todo:
                link_for(p["addr"], self.key).call(("init", pkw, todo), 60.0)
                p["inited"].update(todo)
        ths = [threading.Thread(target=init, args=(p,)) for p in self.procs.values()]
        for t in ths:
            t.start()
        for t in ths:
            t.join()
        for s, k in self.where.items():
            if s not in self.procs[k]["inited"]:
                raise RuntimeError(f"seat {s} was not made in its node")
            self.homes[s] = self.procs[k]["addr"]

    def unplace(self, seat: str) -> None:
        k = self.where.pop(seat, None)
        self.homes.pop(seat, None)
        p = self.procs.get(k) if k else None
        if p is None:
            return
        p["seats"].discard(seat)
        if not p["seats"]:
            self._end(p)
            del self.procs[k]

    def _end(self, p) -> None:
        if p["kind"] == "inproc":
            INPROC.pop(p["sid"], None)
            p["svc"].close()
        elif p["kind"] == "remote":
            try:
                agent_call(p["agent"], self.key, ("kill", [p["name"]]), 10.0)
            except Exception:
                pass
        else:
            if p["popen"].poll() is None:
                p["popen"].kill()
            p["popen"].wait(10)
            p["popen"].stdout.close()
            p["err"].close()

    def close(self) -> None:
        for k in list(self.procs):
            self._end(self.procs.pop(k))
        self.where.clear(); self.homes.clear()
        self._tmp.cleanup()

    # ------------------------------------------------------------------ faults (the lab's fault injector)
    def node_of(self, seat: str) -> dict:
        return self.procs[self.where[seat]]

    def kill(self, seat: str) -> int:
        """Mode 1.5: SIGKILL the OS process that holds the seat. Returns its pid."""
        p = self.node_of(seat)
        if p["kind"] == "remote":
            return agent_call(p["agent"], self.key, ("kill", [p["name"]]), 10.0)[0]
        if p["kind"] != "process":
            raise RuntimeError("only a node process can be killed")
        p["popen"].kill()                              # SIGKILL on POSIX
        p["popen"].wait(10)
        return p["popen"].pid

    def cut_host(self, host: str) -> list:
        """Modes 2, 2.5, 3: cut the simulated host's network: every process on it is told "cut" and goes dark."""
        out = []
        for p in self.procs.values():
            if p["host"] == host and p["kind"] in ("process", "remote"):
                link_for(p["addr"], self.key).call(("cut",), 5.0)
                p["cut"] = True
                out.extend(sorted(p["seats"]))
        return out

    def groups(self, by: str) -> Dict[str, set]:
        """Seats that fall silent together: by seat (mode 1's stub), by process (mode 1.5's kill) or by host (a cut
        network)."""
        if by == "seat":
            return {s: {s} for s in self.where}
        g: Dict[str, set] = {}
        for p in self.procs.values():
            g.setdefault(p["name"] if by == "process" else p["host"], set()).update(p["seats"])
        return g

    def alive(self, seat: str) -> bool:
        k = self.where.get(seat)
        p = self.procs.get(k) if k else None
        if p is None or p.get("cut"):
            return False
        return p["kind"] in ("inproc", "remote") or p["popen"].poll() is None

    def agent_stats(self) -> Dict[tuple, dict]:
        """Each host agent's stats (CPU per node process, RSS, machine cores and memory): counts cores."""
        out = {}
        for ag in sorted(set(self.remote.values())):
            out[tuple(ag)] = agent_call(tuple(ag), self.key, ("stats",), 30.0)
        return out


def agent_call(agent, key: bytes, msg, timeout: float):
    """One request to a host agent itself (spawn, kill, stop, stats)."""
    import socket
    from .wire import recv_frame, send_frame
    ip, port = str(agent[0]), int(agent[1])
    if os.environ.get("PL10_SELF_AGENT") == f"{ip}:{port}":
        ip = "127.0.0.1"
    with socket.create_connection((ip, port), timeout=timeout) as s:
        s.settimeout(timeout)
        send_frame(s, key, msg)
        kind, val = recv_frame(s, key)
    if kind != "ok":
        raise val if isinstance(val, Exception) else RuntimeError(str(val))
    return val


class _Role:
    kind = ""

    def __init__(self, instance: str, run: Pl10Run):
        self.name = self.instance = instance
        self.run = run
        self._ctx = self._placement = self._owner = None
        self._running = False

    def _check(self, placement, ctx):
        if not is_kernel_context(ctx) or placement.instance != self.instance or not ctx.issued(placement):
            raise AuthorityError(f"{self.instance}: placement not issued by the kernel")
        if ctx.instance != self.instance:
            raise AuthorityError(f"{self.instance}: Context speaks for another instance")
        if self._owner is None:
            self._owner = ctx
        elif not self._owner.same_kernel(ctx):
            raise AuthorityError(f"{self.instance}: started by another kernel")
        self.run.own(ctx)

    def _authorized(self, dispatch, epoch):
        if self._ctx is None or not self._ctx.authorized(dispatch, epoch):
            raise AuthorityError(f"{self.instance}: step without the kernel's open dispatch")

    @property
    def ctx(self):
        return self._ctx

    @property
    def placement(self):
        return self._placement

    @property
    def running(self) -> bool:
        return self._running


class NodeRole(_Role):
    """One eCash 2 seat (a core.Checker with its strike.Holder) in the node its Placement names."""
    kind = "ecash2-node"

    def __init__(self, instance, run):
        super().__init__(instance, run)
        self.seat = run.node_seat[instance]

    def start(self, placement, ctx) -> None:
        self._check(placement, ctx)
        self.run.unplace(self.seat)
        self._placement, self._ctx = placement, ctx
        self.run.place(self.seat, placement)
        self._running = True

    def step(self, epoch, dispatch=None) -> dict:
        """A ping. An unreachable node is a protocol event (the strike deals with it), not a failed step."""
        self._authorized(dispatch, epoch)
        try:
            ok = link_for(self.run.homes[self.seat], self.run.key).call(("ping",), 1.0) == "pong"
        except (LinkDown, KeyError):
            ok = False
        return {"role": self.kind, "instance": self.instance, "seat": self.seat, "epoch": int(epoch),
                "reachable": ok, "ok": True}

    def snapshot(self) -> dict:
        c = self.run.control
        r = c.lab.roster if c is not None else None
        return {"seat": self.seat, "where": list(self.run.where.get(self.seat, ())),
                "stake": None if r is None else r.stake.get(self.seat),
                "tombstoned": None if r is None else self.seat in r.tombstoned}

    @property
    def running(self) -> bool:
        return self._running and self.run.alive(self.seat)

    def stop(self) -> None:
        self._running = False
        self.run.unplace(self.seat)


class ControlRole(_Role):
    """The CONTROL component (control.Control) as a role. It starts after every node role (pl10_specs orders it so):
    it waits for the nodes, builds the roster from their keys, tells each node its peers."""
    kind = "ecash2-control"

    def start(self, placement, ctx) -> None:
        self._check(placement, ctx)
        self._placement, self._ctx = placement, ctx
        self.run.ready_all()
        self.run.control = Control(self.run.P, self.run.homes, self.run.key,
                                   self.run.ping_timeout,
                                   str(self.run.root / "strike_book.sqlite") if self.run.durable_book else None)
        self.run.control.push_peers()
        self._running = True

    def summary(self) -> dict:
        c = self.run.control
        if c is None:
            return {"started": False}
        r = c.lab.roster
        return {"roster_epoch": r.current(), "live_seats": len(r.epochs[-1]), "tombstoned": sorted(r.tombstoned),
                "burned_total": r.burned, "strikes": sum(len(v) for v in c.book.struck_nodes.values()),
                "journal_rows": len(c.journal_rows)}

    def step(self, epoch, dispatch=None) -> dict:
        self._authorized(dispatch, epoch)
        return {"role": self.kind, "instance": self.instance, "epoch": int(epoch), "ok": True, **self.summary()}

    def snapshot(self) -> dict:
        return self.summary()

    def stop(self) -> None:
        self._running = False
        self.run.control = None


class WalletRole(_Role):
    """eCash 2 wallets (core.Wallet) of this run. Work functions for the kernel's heartbeat: open accounts, pay,
    retry a stalled payment. Each runs under the open Dispatch and returns the control journal rows it caused, so
    every strike decision is in that epoch's evidence record."""
    kind = "ecash2-wallet"

    def start(self, placement, ctx) -> None:
        self._check(placement, ctx)
        if self.run.control is None:
            raise RuntimeError("the wallet role starts after control (pl10_specs order)")
        self._placement, self._ctx = placement, ctx
        self.wallets: Dict[str, object] = {}
        self.received: Dict[str, list] = {}
        self.run.wallet_role = self
        self._running = True

    def _work(self, label, fn):
        def work(dispatch):
            self._authorized(dispatch, dispatch.epoch)
            c = self.run.control
            c.mode, c.kernel_epoch = dispatch.mode, dispatch.epoch
            start = len(c.journal_rows)
            try:
                out = {"action": label, "ok": True, **fn(c)}
            except Exception as e:
                out = {"action": label, "ok": False, "error": f"{type(e).__name__}: {e}"[:300]}
            out["decisions"] = c.journal_rows[start:]
            return out
        work.__name__ = label
        return work

    def open_accounts(self, names, funds: int = 1_000_000):
        def fn(c):
            for n in names:
                self.wallets[n] = c.lab.open_account(n, funds if n != "shop" else 0)
            return {"opened": list(names)}
        return self._work("open_accounts", fn)

    def pay(self, payer: str, payee: str, amount: int):
        def fn(c):
            w = self.wallets[payer]
            head = dict(w.head)
            cert, got = c.pay(w, [{"payee": self.wallets[payee].account, "amount": amount}])
            self.received.setdefault(payee, []).append(cert)       # the payee's credit, out 0, to fold later
            return {"paid": True, "payer": payer, "amount": amount, "struck": got, "slot": head_digest_hex(head),
                    "body": cert.digest().hex(), "accept_error": getattr(w, "accept_error", None)}
        return self._work("pay", fn)

    def fold(self, name: str, k: int):
        """The account folds k of the credits it received (out 0 of each paying certificate) in one payment to
        nobody: core.Wallet.pay([], [lab.credit(cert, 0), ...]) under control (cores per fold)."""
        def fn(c):
            got_certs = self.received.get(name, [])
            take, self.received[name] = got_certs[:k], got_certs[k:]
            w = self.wallets[name]
            cert, got = c.pay(w, [], folds=[c.lab.credit(x, 0) for x in take])
            return {"paid": True, "payer": name, "folded": len(take), "struck": got, "body": cert.digest().hex(),
                    "accept_error": getattr(w, "accept_error", None)}
        return self._work("fold", fn)

    def retry(self, payer: str):
        def fn(c):
            w = self.wallets[payer]
            cert, got = c.retry(w)
            return {"paid": True, "payer": payer, "struck": got, "body": cert.digest().hex(),
                    "accept_error": getattr(w, "accept_error", None)}
        return self._work("retry", fn)

    def ring(self, ring: dict, bodies: list, proofs: list, prevs: list | None = None):
        """Ring settlement under the open Dispatch: control gathers each wire's draw (each place shown prevs[i], the
        certificate of the head body i spends, R5), strikes a silent place and records the certificate."""
        def fn(c):
            out = c.settle_ring(ring, bodies, proofs, prevs)
            return {"settled": out["why"] is None, "ring": out["ring"], "why": out["why"],
                    "signed": [len(x) for x in out["sigs"]], "refused": out["refused"], "struck": out["struck"]}
        return self._work("ring", fn)

    def lapse(self, pw: dict, head: dict, now: int):
        """The lapse of a pending wire, gathered by control from each place at its own node."""
        def fn(c):
            out = c.lapse_wire(pw, head, now)
            return {"complete": out["complete"], "wire": out["wire"], "signed": sorted(out["sigs"]),
                    "refused": out["refused"], "why": out["why"], "sigs": out["sigs"]}
        return self._work("lapse", fn)

    def step(self, epoch, dispatch=None) -> dict:
        self._authorized(dispatch, epoch)
        return {"role": self.kind, "instance": self.instance, "epoch": int(epoch), "ok": True,
                "wallets": sorted(getattr(self, "wallets", {}))}

    def snapshot(self) -> dict:
        return {"wallets": sorted(getattr(self, "wallets", {}))}

    def stop(self) -> None:
        self._running = False
        self.wallets = {}
        if self.run.wallet_role is self:
            self.run.wallet_role = None


def head_digest_hex(head) -> str:
    from ecash2.core import head_digest
    return head_digest(head).hex()


def pl10_specs(run: Pl10Run):
    """RoleSpecs: every node first (so control finds them placed), then control, then the wallet."""
    specs = [RoleSpec(NodeRole.kind, inst, (lambda inst=inst: NodeRole(inst, run))) for inst in run.node_seat]
    specs.append(RoleSpec(ControlRole.kind, "control", lambda: ControlRole("control", run)))
    specs.append(RoleSpec(WalletRole.kind, "wallet", lambda: WalletRole("wallet", run)))
    return specs
