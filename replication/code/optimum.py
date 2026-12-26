"""Exact comparison on response tables. No calls to the panel policy or cover solver."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import inf


def solve(table, alphabet, t, e, finite=False):
    """Rows are (honest response tuple, required output). Columns are identified tests."""
    rows = tuple(dict.fromkeys(table))
    width = len(rows[0][0])
    # A given batch succeeds iff the error/erasure balls of different outputs
    # are disjoint. Compare *every* such pair, with no top-world restriction.
    differences = {tuple(int(x != y) for x, y in zip(a, b))
                   for (a, out), (b, other) in combinations(rows, 2) if out != other}
    if not differences:
        return 0, 0
    radius = 2*t + e
    if min(map(sum, differences)) <= (radius if finite else 0):
        return inf, inf
    # Trying each test radius+1 times always separates when repetition is allowed.
    choices = combinations if finite else combinations_with_replacement
    cap = width if finite else width * (radius + 1)
    batch = next(k for k in range(1, cap+1)
                 if any(all(sum(d[j] for j in js) > radius for d in differences)
                        for js in choices(range(width), k)))

    # Bit i of layer c denotes row i surviving with exactly c discrepancies.
    # The erasure budget applies on every path independently of the row.
    def bits(pred):
        return sum(1 << i for i, (a, out) in enumerate(rows) if pred(a, out))

    all_rows = (1 << len(rows)) - 1
    classes = [bits(lambda a, out: out == key) for key in {o for _, o in rows}]
    columns = [[bits(lambda a, out: a[j] == z) for z in range(alphabet)]
               for j in range(width)]

    @lru_cache(None)
    def feasible(layers, remaining, allowed, depth):
        union = 0
        for layer in layers:
            union |= layer
        if any(union & mask == union for mask in classes):
            return True
        if not depth or not allowed:
            return False
        for j, col in enumerate(columns):
            if not (allowed >> j) & 1:
                continue
            after = allowed ^ (1 << j) if finite else allowed
            if remaining and not feasible(layers, remaining-1, after, depth-1):
                continue
            for truthful in col:
                nxt = tuple((old & truthful) | (prev & ~truthful)
                            for old, prev in zip(layers, (0,) + layers))
                if any(nxt) and not feasible(nxt, remaining, after, depth-1):
                    break
            else:
                return True
        return False

    adaptive = next(depth for depth in range(batch + 1)
                    if feasible((all_rows,) + (0,)*t, e, (1 << width)-1, depth))
    feasible.cache_clear()
    return batch, adaptive
