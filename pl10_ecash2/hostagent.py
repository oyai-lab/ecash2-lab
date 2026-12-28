"""pl10 host agent: remote start of node processes on another machine.

    python3 -m pl10_ecash2.hostagent BIND_IP PORT RUN_DIR [ADVERTISED_IP]     (run key in PL10_RUN_KEY, hex)

One agent per machine. It listens on ONE port (so a machine needs one opening in the firewall, whatever its number of
nodes) and takes framed requests under the run key (wire.py framing: the HMAC is checked before anything is
unpickled):

  ("spawn", [names])            start one node process per name (python3 -m pl10_ecash2.node 127.0.0.1 NAME DIR),
                                wait until each listens; reply {name: ("relay", ADVERTISED_IP, PORT, name)}
  ("fwd", name, msg, timeout)   pass msg to that node on 127.0.0.1 and return its reply; ("down", why) if the node
                                cannot be reached or does not answer in time (the caller makes it LinkDown -> Silent)
  ("kill", [names])             SIGKILL those node processes (mode 1.5 silence)
  ("stop",)                     SIGKILL every node of this agent
  ("stats",)                    per node: CPU seconds (user + system) and RSS; the agent's own CPU; machine cores,
                                load and memory; so a driver can count cores per payment across machines

Node processes stay on 127.0.0.1; only the agent's port faces the network. A cut node (op "cut") blackholes as in
node.py, and the agent's forward of it times out, so the caller sees silence exactly as with a direct link.
"""
from __future__ import annotations

import os
import resource
import socket
import socketserver
import subprocess
import sys
import threading
import time
from pathlib import Path

from .wire import recv_frame, send_frame

ROOT = Path(__file__).resolve().parents[1]
TICK = os.sysconf("SC_CLK_TCK")


def _cpu_s(pid):
    try:
        f = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
        return (int(f[11]) + int(f[12])) / TICK
    except OSError:
        return 0.0


def _rss_kb(pid):
    try:
        for line in open(f"/proc/{pid}/status"):
            if line.startswith("VmRSS:"):
                return int(line.split()[1])
    except OSError:
        pass
    return 0


def _mem_kb():
    out = {}
    try:
        for line in open("/proc/meminfo"):
            k, v = line.split(":", 1)
            if k in ("MemTotal", "MemAvailable"):
                out[k] = int(v.split()[0])
    except OSError:
        pass
    return out


class Agent:
    def __init__(self, port: int, run_dir: str, key: bytes, advertised: str):
        self.port, self.dir, self.key, self.adv = port, Path(run_dir), key, advertised
        self.dir.mkdir(parents=True, exist_ok=True)
        self.nodes: dict = {}          # name -> {popen, port, err}
        self.lock = threading.Lock()

    def spawn(self, names, timeout: float = 120.0):
        env = dict(os.environ, PYTHONPATH=os.pathsep.join(filter(None, [str(ROOT), os.environ.get("PYTHONPATH")])),
                   PL10_SELF_AGENT=f"{self.adv}:{self.port}")
        new = []
        for n in names:
            with self.lock:
                if n in self.nodes:
                    continue
                d = self.dir / n
                d.mkdir(parents=True, exist_ok=True)
                err = open(d / "stderr.log", "wb")
                pop = subprocess.Popen([sys.executable, "-m", "pl10_ecash2.node", "127.0.0.1", n, str(d)],
                                       cwd=str(ROOT), env=env, stdout=subprocess.PIPE, stderr=err)
                self.nodes[n] = {"popen": pop, "port": None, "err": err}
                new.append(n)

        def wait(n):
            line = self.nodes[n]["popen"].stdout.readline().decode().split()
            if len(line) == 2 and line[0] == "ready":
                self.nodes[n]["port"] = int(line[1])
        ts = [threading.Thread(target=wait, args=(n,), daemon=True) for n in new]
        for t in ts:
            t.start()
        end = time.monotonic() + timeout
        for t in ts:
            t.join(max(0.0, end - time.monotonic()))
        bad = [n for n in names if self.nodes.get(n, {}).get("port") is None]
        if bad:
            raise RuntimeError(f"nodes did not start on {self.adv}: {bad[:5]} (see {self.dir}/<name>/stderr.log)")
        return {n: ("relay", self.adv, self.port, n) for n in names}

    def fwd(self, name, msg, timeout):
        p = self.nodes.get(name)
        if p is None or p["port"] is None:
            return ("down", "no such node")
        try:
            with socket.create_connection(("127.0.0.1", p["port"]), timeout=timeout) as s:
                s.settimeout(timeout)
                send_frame(s, self.key, msg)
                return recv_frame(s, self.key)
        except Exception as e:                         # refused, reset, timeout, bad frame: the node is silent
            return ("down", type(e).__name__)

    def kill(self, names):
        out = []
        for n in names:
            p = self.nodes.get(n)
            if p and p["popen"].poll() is None:
                p["popen"].kill()
                p["popen"].wait(10)
                out.append(p["popen"].pid)
        return out

    def stop(self):
        k = self.kill(list(self.nodes))
        for p in self.nodes.values():
            try:
                p["popen"].stdout.close()
                p["err"].close()
            except Exception:
                pass
        self.nodes.clear()
        return len(k)

    def stats(self):
        ru = resource.getrusage(resource.RUSAGE_SELF)
        nodes = {n: {"cpu_s": _cpu_s(p["popen"].pid), "rss_kb": _rss_kb(p["popen"].pid)}
                 for n, p in self.nodes.items() if p["popen"].poll() is None}      # live nodes only
        return {"host": self.adv, "cores": os.cpu_count(), "load1": os.getloadavg()[0], "mem_kb": _mem_kb(),
                "agent_cpu_s": ru.ru_utime + ru.ru_stime, "nodes": nodes}


class _Server(socketserver.ThreadingTCPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 1024


def serve(bind: str, port: int, run_dir: str, key: bytes, advertised: str):
    ag = Agent(port, run_dir, key, advertised)

    class Handler(socketserver.BaseRequestHandler):
        def handle(self):
            s = self.request
            try:
                msg = recv_frame(s, key)
            except Exception:
                return                                 # nothing unauthenticated is acted on
            try:
                op = msg[0]
                if op == "fwd":
                    out = ag.fwd(msg[1], msg[2], float(msg[3]))
                elif op == "spawn":
                    out = ("ok", ag.spawn(list(msg[1])))
                elif op == "kill":
                    out = ("ok", ag.kill(list(msg[1])))
                elif op == "stop":
                    out = ("ok", ag.stop())
                elif op == "stats":
                    out = ("ok", ag.stats())
                else:
                    out = ("err", ValueError(f"unknown op {op!r}"))
            except Exception as e:
                out = ("err", RuntimeError(f"{type(e).__name__}: {e}"))
            try:
                send_frame(s, key, out)
            except OSError:
                pass

    srv = _Server((bind, port), Handler)
    ag.port = srv.server_address[1]                    # port 0: the port the system gave
    print(f"agent {advertised}:{srv.server_address[1]}", flush=True)
    try:
        srv.serve_forever(poll_interval=0.05)
    finally:
        ag.stop()


if __name__ == "__main__":
    a = sys.argv[1:]
    serve(a[0], int(a[1]), a[2], bytes.fromhex(os.environ["PL10_RUN_KEY"]), a[3] if len(a) > 3 else a[0])
