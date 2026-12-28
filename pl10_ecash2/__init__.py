"""pl10 — the public eCash 2 release, liveness strike included, behind the kernel's Role contract, modes 1 to 2.5.

The eCash 2 package is the public release, copied unchanged under vendor_ecash2_pub/.

  wire.py     authenticated framing over TCP on 127.0.0.1 (HMAC-SHA256, checked before anything is unpickled), the
              in-process link of mode 1, and SeatProxy, which stands in for a Checker that lives in a node; a link
              that fails or times out is Silent, which is how eCash 2 itself names a node that does not answer.
  node.py     NodeService: a node (an OS process from mode 1.5 up, an object in mode 1) holding eCash 2 seats, each a
              core.Checker with its strike.Holder, and the copy of the roster and strike book that control pushes.
  control.py  the CONTROL component: the roster, the strike book (ControlledBook: a strike.StrikeBook that journals
              and gates every strike), the strike orchestration (fill: strike.fill's steps with each witness pinging
              the node from its own node).
  roles.py    NodeRole, ControlRole, WalletRole and Pl10Run (the run context: node processes by host and process).
"""
import sys
from pathlib import Path

VENDOR = Path(__file__).resolve().parents[1] / "vendor_ecash2_pub"
if str(VENDOR) not in sys.path:
    sys.path.insert(0, str(VENDOR))
# Import the parts from their modules (pl10_ecash2.roles, .control): a node process imports only node and wire.

# The public release's stake book (core._StakeBook, a dict with a `dirty` slot) does not survive pickle: the items
# are set before the slot is restored. The lab ships rosters to node processes by pickle, so it registers a reducer
# that rebuilds the book from its items and its dirty set (lab glue only; the release is not changed).
import copyreg as _copyreg
from ecash2 import core as _core


def _sb_rebuild(items, dirty):
    b = _core._StakeBook(items)
    b.dirty = dirty
    return b


_copyreg.pickle(_core._StakeBook, lambda b: (_sb_rebuild, (dict(b), b.dirty)))
