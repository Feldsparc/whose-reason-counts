"""Optimal covers on small instances, renewal policy and scarce binary design."""
from collections import deque
from functools import lru_cache
from math import inf


def cover(menu, demand, finite=False):
    """BFS. Return a shortest tuple of panel IDs, or None for impossible."""
    start = tuple(demand), (1 << len(menu))-1
    if not any(demand):
        return ()
    queue = deque([(start, ())])
    seen = {start}
    while queue:
        (need, mask), path = queue.popleft()
        for j, panel in enumerate(menu):
            if not mask >> j & 1:
                continue
            rest = tuple(max(0, x-(i in panel)) for i, x in enumerate(need))
            if not any(rest):
                return path + (j,)
            state = rest, mask ^ (1 << j) if finite else mask
            if rest != need and state not in seen:
                seen.add(state)
                queue.append((state, path + (j,)))
    return None


def choose(slots, source, t, history):
    """One next ID or a completed answer. History includes only returned grades.

    Each history item records the slot index renewed and the new report.
    Erasures are handled by calling again with exactly the same history.
    """
    if len(history) < len(slots):
        return len(history), None
    live = [None] * len(slots)
    groups = [[] for _ in range(max(source)+1)]
    for i, x in history:
        live[i] = x
        groups[source[slots[i]]].append(x)
    out = []
    for g, grades in enumerate(groups):
        lo, i = min((x, i) for i, x in enumerate(live) if source[slots[i]] == g)
        hi = sorted(grades)[t]
        if lo < hi:
            return i, None
        if lo > hi:
            raise ValueError("inconsistent transcript")
        out.append(lo)
    return None, tuple(out)


def ordered(menu, n):
    """One binary list, unique test IDs, t=1, e=0. DP over positive prefixes."""
    def used(mask, i):
        return sum(i in test for j, test in enumerate(menu) if mask >> j & 1)

    @lru_cache(None)
    def visit(mask):
        hits = [used(mask, i) for i in range(n)]
        k = bin(mask).count("1")
        if min(hits) >= 2:
            return k
        best = inf
        for j, test in enumerate(menu):
            if mask >> j & 1:
                continue
            nxt = mask | (1 << j)
            remaining = [p for h, p in enumerate(menu) if not nxt >> h & 1]
            demand = [max(0, 1 + (i in test) - h) for i, h in enumerate(hits)]
            suffix = cover(remaining, demand, True)
            if suffix is not None:
                best = min(best, max(k+1+len(suffix), visit(nxt)))
        return best

    return visit(0)
