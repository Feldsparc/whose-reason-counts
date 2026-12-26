"""Construct response families directly. Compare covering predictions with decision trees."""
from csv import DictReader, writer
from itertools import combinations, product
from math import inf
from pathlib import Path
from io import StringIO
import sys

from optimum import solve
from panels import cover


ROOT = Path(__file__).resolve().parent
BUDGETS = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)]
TRIANGLE = [(0, 1), (0, 2), (1, 2)]
TWO = TRIANGLE + [(3, 4), (3, 5), (4, 5)]


def hit(sets, width, r):
    """Minimize total multiplicity by enumerating bounded count vectors.

    No column needs more than r copies. Ignore redundant supersets.
    """
    sets = set(sets)
    minimal = [s for s in sets if not any(z < s for z in sets)]
    return min((sum(x) for x in product(range(r+1), repeat=width)
                if all(sum(x[j] for j in s) >= r for s in minimal)), default=inf)


def predict(table, t, e):
    ref, = {a for a, y in table if y}
    sets = [frozenset(j for j, z in enumerate(a) if z != ref[j])
            for a, y in table if not y]
    assert sets
    return hit(sets, len(ref), 2*t+e+1), hit(sets, len(ref), t+1)+t+e


def families(log, q, ref):
    others = [a for a in product(range(q), repeat=len(ref)) if a != ref]
    for mask in range(1, 1 << len(others)):
        rows = [(ref, True)] + [(a, False) for i, a in enumerate(others) if mask >> i & 1]
        for t, e in BUDGETS:
            costs = solve(rows, q, t, e)
            assert costs == predict(rows, t, e), (rows, t, e, costs)
            log.writerow(["families", mask, q, t, e, *costs, ""])
    return mask * len(BUDGETS)


def report(x, panels):
    return tuple(min(x[i] for i in panel) for panel in panels)


def link_cases(log):
    for q in (2, 3):
        rows = [(report(x, TWO), (min(x[:3]), min(x[3:])))
                for x in product(range(q), repeat=6)]
        for e in (0, 1):
            costs = solve(rows, q, 1, e)
            assert costs == (10+2*e, 7+e)
            log.writerow(["vector", "two triangles", q, 1, e, *costs, 9+e])
    for rule, expected in [("hidden", (inf, inf)), ("free", (13, 9)),
                           ("joint", (8, 6)), ("judge", (8, 6)), ("both", (3, 3))]:
        rows = []
        for x in product(range(2), repeat=7):
            p, j, i = min(x[:3]), min(x[3:6]), x[6]
            if (rule == "joint" and p and i and not j or
                    rule == "judge" and i and not j or
                    rule == "both" and i and not (p and j)):
                continue
            answers = report(x, TWO) + (() if rule == "hidden" else (i,))
            rows.append((answers, p and j and i))
        costs = solve(rows, 2, 1, 0)
        assert predict(rows, 1, 0) == expected == costs, rule
        log.writerow(["adoption", rule, 2, 1, 0, *costs, ""])


def boundaries():
    xs = [(1, 1, 0), (1, 0, 1), (0, 1, 1)]
    ys = xs + [(1, 1, 1)]
    assert not any(map(all, xs)) and any(map(all, ys))
    for p in TRIANGLE:
        assert all(max(report(x, [p])[0] for x in rows) == 1 for rows in (xs, ys))
    for second, expected in [((0, 0), (6, 5)), ((1, 0), (inf, inf))]:
        rows = [((1, 1), True), ((1, 0), False), (second, True)]
        assert predict(rows[:2], 1, 0) == (3, 3)
        assert solve(rows, 2, 1, 0) == expected
    # Test all small members of the subset example directly.
    for m in range(2, 7):
        for k in range(1, min(m, 3)+1):
            fields = list(map(frozenset, combinations(range(m), k)))
            for r in range(1, k+1):
                assert hit(fields, m, r) == m-k+r


def stock(log):
    menu = TRIANGLE + [(0,), (1,), (2,)]
    suffix = [[1, 2, 3, 4], [2, 3, 5], [4, 5]]
    rows = [(report(x, menu), min(x)) for x in product(range(2), repeat=3)]
    costs = solve(rows, 2, 1, 0, finite=True)
    assert costs == (6, 5)
    worst = 0
    for a, y in rows:
        for flip in range(-1, len(menu)):  # -1 for no flip
            queue, path, lows = [0, 1, 2], [], 0
            while queue and lows < 2:
                j = queue.pop(0)
                path.append(j)
                if a[j] == int(j == flip):
                    lows += 1
                    if lows == 1:
                        queue = list(suffix[j])
            assert (lows < 2) == y and len(set(path)) == len(path)
            worst = max(worst, len(path))
    assert worst == 5
    log.writerow(["once", "pairs and singles", 2, 1, 0, *costs, ""])


def compare(log):
    deltas = []
    with (ROOT / "cases.csv").open(newline="") as f:
        for row in DictReader(f):
            if row["family"] != "renew":
                continue
            assert [row[k] for k in ("grades", "errors", "losses", "once")] == list("2100")
            scopes = row["menu"].split("/")
            panels = [tuple(map(int, s)) for s in scopes]
            ordinary = len(cover(panels, [1]*len(row["groups"])))
            assert int(row["repeat"]) == 3*ordinary
            separate = 2*ordinary+1
            delta = separate - int(row["adaptive"])
            assert delta == int({"01", "02", "12"} <= set(scopes) and "012" not in scopes)
            deltas.append(delta)
            log.writerow(["simple", row["menu"], 2, 1, 0, row["batch"], row["adaptive"], separate])
    assert len(deltas) == 115 and sum(deltas) == 8


def build():
    data = StringIO()
    log = writer(data, lineterminator="\n")
    log.writerow(["family", "instance", "alphabet", "errors", "losses", "fixed", "adaptive", "separate"])
    compare(log)
    boundaries()
    stock(log)
    link_cases(log)
    assert families(log, 2, (1, 1, 1)) == 635
    assert families(log, 3, (2, 0)) == 1275
    return data.getvalue().encode()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    data = build()
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.buffer.write(data)
    else:
        assert not sys.argv[1:] and data == (ROOT / "extensions.csv").read_bytes()
        print("PASS 107 ties and 8 savings, common record, stock, links, 635 binary and 1275 ternary cases")
