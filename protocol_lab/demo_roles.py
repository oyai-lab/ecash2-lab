"""Minimal roles used to exercise the kernel. Counting ledger only; the real
roles (the eCash 2 node, control and wallet roles) sit
behind the same Role contract. A demo role checks the contract as a real one
must (I7): it starts only under an issued Placement and steps only under the
open Dispatch."""
from typing import Dict, Optional
from .kernel import Placement, Context, Dispatch, AuthorityError, is_kernel_context

class CounterRole:
    def __init__(self, name: str):
        self.name = name; self.count = 0; self._placement = None; self._ctx = None; self._owner = None; self._running = False
    def start(self, placement: Placement, ctx: Context):
        if not is_kernel_context(ctx) or not ctx.issued(placement):
            raise AuthorityError(f"{self.name}: placement not issued by the kernel")
        if self._owner is None:
            self._owner = ctx                                   # owned by the kernel and instance that first started it (I7)
        elif not self._owner.same_kernel(ctx) or ctx.instance != self._owner.instance:
            raise AuthorityError(f"{self.name}: started by another kernel or for another instance")
        self._placement = placement; self._ctx = ctx; self.count = 0; self._running = True   # k12 G132: held privately
    def step(self, epoch: int, dispatch: Optional[Dispatch] = None) -> Dict:
        if not self._running:                                   # k10 G92: a stopped role does not step (R8)
            raise AuthorityError(f"{self.name}: step on a stopped role")
        if self._ctx is None or not self._ctx.authorized(dispatch, epoch):
            raise AuthorityError(f"{self.name}: step without the kernel's open dispatch")
        self.count += 1
        return {"epoch": epoch, "count": self.count, "host": self.placement.host}
    @property
    def ctx(self):                                              # k12 G132: read-only; authorization uses _ctx
        return self._ctx
    @property
    def placement(self):
        return self._placement
    def snapshot(self) -> Dict:
        return {"count": self.count, "simulated": self.placement.simulated}
    @property
    def running(self) -> bool:                                  # k9 F4
        return self._running
    def stop(self): self._running = False
