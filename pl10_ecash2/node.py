"""pl10 node: eCash 2 seats in one node service.

A NodeService holds one or more seats. Each seat is the current eCash 2 code unchanged: a core.Checker (its own
Ed25519 and BLS keys, its own durable memory, a sqlite file in the node's directory) and a strike.Holder (its durable
per-slot sign record, rule D, a sqlite file too), both made here, in the node's own process; their keys never leave it.

The roster is the consortium's ledger, which control keeps (modes 1 to 2.5) and which only control changes. A node
holds a copy: control piggybacks the ledger on its next call whenever it has changed since the node's last copy
(op "v"). The strike book's record (paid, struck, replaced, rep_epoch, hard, drawn) travels with it into a
StrikeBook mirror made here (StrikeBook.__new__, its own fields set; its methods are eCash 2's own), so a node's
Checker and Holder check rules R and O against the roster's record by eCash 2's own code.

Ops (every op names a seat of this node, except init, peers, ping, cut):
  init, peers, keys, behavior, call (a Checker protocol method), wire (the seat's signature on a wire record),
  alive (strike.node_alive: the node's own signed answer to a ping), testify (this seat as a drawn witness: it pings
  the node itself, over its own link, and signs "no answer" only if the node does not answer in time; a signed
  answer is handed back for the roster, rule A), holder_sign, holder_record, record, set_delay, set_behavior.

Run as a process:  python3 -m pl10_ecash2.node HOST NAME DIR   (run key in PL10_RUN_KEY, hex). It listens on
HOST, port 0, and prints "ready PORT". Op "cut" (from the lab's fault injector) blackholes the node: from then on it
accepts connections and never answers, as a firewall that drops a host's packets would (mode 2's "network cut").
"""
from __future__ import annotations

import os
import pickle
import socket
import socketserver
import sys
import threading
import time

if __package__ in (None, ""):                         # run as a script
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import pl10_ecash2                                     # noqa: E402,F401  (puts the vendored eCash 2 on sys.path)
from ecash2.core import Checker, H, Net, Params, Roster, Silent, head_digest, wire_msg   # noqa: E402
from ecash2 import strike                                                                 # noqa: E402
from pl10_ecash2.wire import LinkDown, SeatProxy, link_for, recv_frame, send_frame       # noqa: E402

BOOK_FIELDS = ("paid", "struck", "replaced", "rep_epoch", "struck_nodes", "hard", "drawn")
LOCAL = {"lock", "burn_lock", "_ranked", "epoch_hooks", "repoll_keys", "repoll_due", "strike_book"}


def roster_state(roster, book) -> bytes:
    """The ledger as control sends it: the roster's shared fields and the strike book's record."""
    with roster.lock:
        r = {k: v for k, v in roster.__dict__.items() if k not in LOCAL and not k.startswith("evidence_")}
        blob = pickle.dumps(r, protocol=5)
    b = {f: getattr(book, f) for f in BOOK_FIELDS} if book is not None else None
    with (book.lock if book is not None else threading.Lock()):
        bb = pickle.dumps(b, protocol=5)
    return pickle.dumps((blob, bb), protocol=5)


class NodeService:
    def __init__(self, name: str, key: bytes, run_dir: str):
        self.name, self.key, self.dir = name, key, run_dir
        os.makedirs(run_dir, exist_ok=True)
        self.roster, self.net = Roster(), Net()
        self.mine: dict = {}
        self.holders: dict = {}
        self.P = None
        self.book = None
        self.digest = None
        self.delay: dict = {}          # (seat, op) -> seconds (test: an honest but slow seat)
        self.ping_timeout = 1.0
        self.links: dict = {}
        self.lock = threading.Lock()
        self.cut = False

    # ------------------------------------------------------------------ links between nodes
    def peer_call(self, addr, msg, timeout):
        lk = self.links.get(tuple(addr))
        if lk is None:
            lk = self.links.setdefault(tuple(addr), link_for(addr, self.key))
        return lk.call(msg, timeout)

    # ------------------------------------------------------------------ ledger copy
    def _load(self, blob: bytes):
        rb, bb = pickle.loads(blob)
        state, book = pickle.loads(rb), pickle.loads(bb)
        with self.roster.lock:
            self.roster.__dict__.update(state)
            self.roster._ranked = {}
        if book is not None and self.book is not None:
            with self.book.lock:
                for f in BOOK_FIELDS:
                    setattr(self.book, f, book[f])

    # ------------------------------------------------------------------ requests
    def handle(self, msg):
        try:
            return ("ok", self._handle(msg))
        except Exception as e:
            try:
                pickle.dumps(e)
            except Exception:
                e = RuntimeError(f"{type(e).__name__}: {e}")
            return ("err", e)

    def _wait(self, seat, op):
        d = self.delay.get((seat, op))
        if d:
            time.sleep(d)

    def _handle(self, msg):
        op = msg[0]
        if op == "v":                                  # (v, digest, blob or None, inner)
            _, digest, blob, inner = msg
            if blob is not None:
                with self.lock:
                    self._load(blob)
                    self.digest = digest
            elif self.digest != digest:
                return ("stale",)
            return ("done", self._handle(inner))
        if op == "ping":
            return "pong"
        if op == "init":
            _, pkw, seats = msg
            with self.lock:
                if self.P is None:
                    self.P = Params(**pkw)
                    self.book = strike.StrikeBook.__new__(strike.StrikeBook)    # the mirror: eCash 2's methods,
                    self.book.__dict__.update(P=self.P, roster=self.roster, clock=time.monotonic, sleep=time.sleep,
                                              lock=threading.Lock(), requests={}, last_req={},
                                              **{f: {} for f in BOOK_FIELDS})
                    self.roster.strike_book = self.book
                out = {}
                for s in seats:
                    c = Checker(s, self.P, self.roster, self.net, self.dir)
                    self.mine[s] = c
                    self.net.add(c)
                    self.holders[s] = strike.Holder(self.P, s, c.sk, os.path.join(self.dir, f"holder_{s}.db"),
                                                    book=self.book)
                    out[s] = (c.vk, c.bpk, c.bpop)
            return out
        if op == "peers":                              # every other seat, reached through its node's address
            _, peers, ping_timeout = msg
            self.ping_timeout = float(ping_timeout)
            for s, addr in peers.items():
                if s not in self.mine:
                    self.net.checkers[s] = SeatProxy(s, addr, self.peer_call, self.P.call_timeout + 0.5)
            return True
        seat = msg[1]
        if seat not in self.mine:
            raise KeyError(f"{seat} is not a seat of node {self.name}")
        c = self.mine[seat]
        if op == "keys":
            return (c.vk, c.bpk, c.bpop)
        if op == "behavior":
            return c.behavior
        if op == "call":
            _, _, name, a, k = msg
            if name not in SeatProxy.METHODS:
                raise PermissionError(f"{name} is not a protocol method")
            self._wait(seat, name)
            return getattr(c, name)(*a, **k)
        if op == "wire":                               # (wire, seat, wire record): this seat's consortium signature
            if c.behavior == "silent" or self.roster.key(self.roster.current(), seat) is None:
                raise Silent(seat)
            return c.sk.sign(wire_msg(msg[2])).signature.hex()
        if op == "alive":                              # (alive, node seat, req_id, head)
            self._wait(seat, "alive")
            return strike.node_alive(c, msg[2], msg[3])
        if op == "testify":                            # (testify, witness seat, req_id, node, slot, head, node addr)
            _, _, req_id, node, slot, head, node_addr = msg
            if c.behavior in strike.SILENT:
                raise Silent(seat)
            if head_digest(head) != slot:
                raise ValueError("the head is not the request's slot")
            try:
                rec, sig = self.peer_call(node_addr, ("alive", node, req_id, head), self.ping_timeout)
            except (LinkDown, Silent):
                return ("no_answer", c.sk.sign(strike.no_answer_msg(req_id, node, slot)).signature)
            return ("alive", rec, sig)                 # the node answered: handed to the roster (rule A)
        if op == "holder_sign":                        # (holder_sign, seat, slot, body, for_node)
            return self.holders[seat].sign(msg[2], msg[3], msg[4])
        if op == "holder_record":
            return self.holders[seat].record(msg[2])
        if op == "record":                             # (record, seat, account, index): the seat's durable claim
            row = c.mem.lookup(H("claim", msg[2], msg[3]))
            return None if row is None else row[0]
        if op == "set_delay":                          # (set_delay, seat, op, seconds)
            self.delay[(seat, msg[2])] = float(msg[3])
            return True
        if op == "set_behavior":                       # mode 1's stub: eCash 2's own Checker.behavior
            c.behavior = msg[2]
            return True
        raise ValueError(f"unknown op {op!r}")

    def close(self):
        for h in self.holders.values():
            try:
                h.close()
            except Exception:
                pass
        for c in self.mine.values():
            try:
                c.mem.close()
            except Exception:
                pass


# ---------------------------------------------------------------------------------------------- process form
class _Server(socketserver.ThreadingTCPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128


def serve(host: str, name: str, run_dir: str, key: bytes):
    svc = NodeService(name, key, run_dir)

    class Handler(socketserver.BaseRequestHandler):
        def handle(self):
            s = self.request
            if svc.cut:
                self._blackhole(s)
                return
            try:
                msg = recv_frame(s, key)
            except Exception:
                return
            if svc.cut:
                self._blackhole(s)
                return
            if msg == ("cut",):
                svc.cut = True                         # acknowledged, then the node goes dark
                send_frame(s, key, ("ok", True))
                return
            out = svc.handle(msg)
            if svc.cut:
                self._blackhole(s)
                return
            send_frame(s, key, out)

        @staticmethod
        def _blackhole(s):
            """A cut network: the bytes go nowhere and nothing comes back; the caller's own timeout ends it."""
            s.settimeout(30.0)
            try:
                while s.recv(65536):
                    pass
            except OSError:
                pass

    srv = _Server((host, 0), Handler)
    print(f"ready {srv.server_address[1]}", flush=True)
    srv.serve_forever(poll_interval=0.05)


if __name__ == "__main__":
    serve(sys.argv[1], sys.argv[2], sys.argv[3], bytes.fromhex(os.environ["PL10_RUN_KEY"]))
