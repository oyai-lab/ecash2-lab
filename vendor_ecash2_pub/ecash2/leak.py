def _tally(P) -> bool:
    return getattr(P, "miss_tally", False)

def stall_epoch(P, roster, e: int) -> bool:
    book = getattr(roster, "miss_book", None)
    stalls = getattr(book, "stalls", {}).get(e, {}) if book is not None else {}
    return len(stalls) >= P.stall_min

def silent_in_stall(P, roster, e: int) -> list:

    from .core import node_key
    book = getattr(roster, "miss_book", None)
    keys = set()
    for ks in (getattr(book, "stalls", {}).get(e, {}) if book is not None else {}).values():
        keys |= ks
    seats = roster.epochs[e]
    if _tally(P):
        from . import misstally
        pen = misstally.penalized(P, roster, e)
        nodes = getattr(P, "distinct_nodes", False)
        seats = [s for s in seats if (node_key(roster, e, s) if nodes else s) in pen]
    if getattr(P, "distinct_nodes", False):
        return sorted(s for s in seats if node_key(roster, e, s) in keys)
    return sorted(s for s in seats if s in keys)

def apply(P, roster, e: int) -> dict:

    done = roster.__dict__.setdefault("leak_done", {})
    if e in done:
        return {}
    if not stall_epoch(P, roster, e):
        roster.leak_run = 0
        done[e] = {}
        return {}
    roster.leak_run = getattr(roster, "leak_run", 0) + 1
    share = min(1.0, P.leak_rate * roster.leak_run)
    out = {}
    weight = {}
    if _tally(P):
        from . import misstally
        from .core import node_key
        proven = roster.tally_book.proven(e)
        for s in roster.epochs[e]:
            u = node_key(roster, e, s) if getattr(P, "distinct_nodes", False) else s
            weight[s] = len(proven.get(u, [])) / P.tally_min
    with roster.burn_lock:
        for s in silent_in_stall(P, roster, e):
            have = roster.stake.get(s, 0)
            amt = min(have, int(have * min(1.0, share * weight.get(s, 1.0))))
            if amt > 0:
                roster.stake[s] = have - amt
                roster.burned += amt
                out[s] = amt
    done[e] = out
    return out
