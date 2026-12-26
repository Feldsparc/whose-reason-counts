"""Generate all verification rows and compare to the stored table by default."""
import csv
import io
from itertools import combinations, product
from math import inf
from pathlib import Path
import sys

from optimum import solve
from panels import choose, cover, ordered


def subsets(items):
    for size in range(1, len(items)+1):
        yield from combinations(items, size)


def run_policy(slots, src, row, goal, g, t, e):
    """Walk every legal report string including early stops. Count terminal paths."""
    def walk(history=(), errors=0, losses=0):
        if len(history) > len(slots)+errors:
            raise AssertionError("exceeded actual faults")
        i, result = choose(slots, src, t, history)
        if i is None:
            assert result == goal and losses <= e and errors <= t
            return 1
        truth = row[slots[i]]
        total = walk(history, errors, losses+1) if losses < e else 0
        for x in range(g):
            if x == truth or errors < t:
                total += walk(history + ((i, x),), errors+(x != truth), losses)
        return total
    return walk()


def size(path):
    return inf if path is None else len(path)


def check(name, groups, menu, g=2, t=1, e=0, edges=(), finite=False,
          target="vector", linked=False):
    n = len(groups)
    assert set(groups) == set(range(max(groups)+1))
    assert all(len({groups[i] for i in test}) == 1 for test in menu)
    src = [groups[test[0]] for test in menu]
    minimal = [int(all(i != j for _, j in edges)) for i in range(n)]
    table, data = [], []
    for values in product(range(g), repeat=n):
        if any(values[i] > values[j] for i, j in edges):
            continue
        replies = tuple(min(values[i] for i in test) for test in menu)
        goal = tuple(min(x for x, a in zip(values, groups) if a == b)
                     for b in range(max(groups)+1))
        out = {"vector": goal, "contrast": len(set(goal)) > 1,
               "joint": min(goal) == g-1}[target]
        table.append((replies, out))
        data.append((replies, goal))
    batch, adaptive = solve(table, g, t, e, finite)
    paths = 0
    if not linked:
        def plan(r):
            return cover(menu, [r*m for m in minimal], finite)
        repeat = (2*t+e+1)*size(plan(1)) if not finite else "-"
        assert batch == size(plan(2*t+e+1)), name
        if not finite:
            slots = plan(t+1)
            assert adaptive == size(slots)+t+e, name
            if slots:
                paths = sum(run_policy(slots, src, a, o, g, t, e) for a, o in data)
        elif t == 1 and not e:
            assert g == 2 and not edges and max(groups) == 0
            assert ordered(menu, n) == adaptive, name
    else:
        repeat = "-"
        assert batch == n and adaptive == n.bit_length(), name
    return (name, "".join(map(str, groups)),
            "/".join("".join(map(str, a)) for a in menu), g, t, e, int(finite),
            target, " ".join(f"{i}<{j}" for i, j in edges),
            len(data), batch, adaptive, repeat, paths)


def cases():
    # Every covering simple menu up to 3 labeled fields, including nonminimal menus.
    for n in range(1, 4):
        fields = tuple(range(n))
        for menu in subsets(tuple(subsets(fields))):
            if set().union(*menu) != set(fields):
                continue
            for finite in (False, True):
                yield check("inventory" if finite else "renew", (0,)*n, menu,
                            finite=finite)
    pairs = ((0, 1), (0,), (1,), (2, 3), (2,), (3,))
    singles = tuple((i,) for i in range(4))
    tri = ((0, 1), (0, 2), (1, 2))
    both = tri + ((3, 4), (3, 5), (4, 5))
    for name, groups, menu, t, e in (
            ("two", (0,0,1,1), pairs, 1, 0),
            ("unbundled", (0,0,1,1), singles, 1, 0),
            ("triangle", (0,0,0), tri, 1, 0),
            ("double", (0,0,0,1,1,1), both, 1, 0),
            ("double-loss", (0,0,0,1,1,1), both, 1, 1),
            ("two-loss", (0,0,1,1), pairs, 0, 1)):
        yield check(name, groups, menu, t=t, e=e)
    for goal in ("vector", "joint", "contrast"):
        yield check("ordinal", (0,0,1), ((0,), (1,), (0,1), (2,)),
                    g=3, e=1, edges=((0,1),), target=goal)
    yield check("cluster", (0,0,0), tri, g=3, t=2, e=1)
    yield check("missing", (0,0), ((1,),), edges=((0,1),))
    for n in range(1, 6):
        fields = tuple(range(n))
        individual = tuple((i,) for i in fields)
        edges = tuple(zip(fields, fields[1:]))
        yield check("chain", fields, individual, t=0, edges=edges, linked=True)
        for t in (1, 2):
            row = check("scarce", (0,)*n, (fields,)*(2*t) + individual,
                        t=t, finite=True)
            assert row[10] == row[11] == 2*t+n
            yield row
    # All multisets with 0..3 copies of each possible binary panel on two fields.
    for counts in product(range(4), repeat=3):
        if any(counts):
            menu = sum(((p,)*c for p, c in zip(((0,), (1,), (0,1)), counts)), ())
            yield check("copies", (0,0), menu, finite=True)


def ablations():
    # History is essential. Replacing just the current minimum loops on (1,0).
    live = [1, 0]
    for _ in range(4):
        assert min(live) < sorted(live)[1]
        live[live.index(min(live))] = 0
    assert live == [1, 0]
    assert choose((0,0), (0,), 1, ((0,1), (1,0), (1,0))) == (None, (0,))
    # Under a common upstream error the same report string has two outcomes.
    assert solve([((0,), 0), ((0,), 1)], 2, 0, 0) == (inf, inf)


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    ablations()
    rows = list(cases())
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow("family groups menu grades errors losses once target order worlds "
                    "batch adaptive repeat paths".split())
    writer.writerows(rows)
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(buf.getvalue())
        return
    assert not sys.argv[1:]
    assert Path(__file__).with_name("cases.csv").read_bytes() == buf.getvalue().encode()
    print("family rows feasible strict_gain waste worlds paths")
    for group in sorted({r[0] for r in rows} | {"ALL"}):
        rr = [r for r in rows if group in ("ALL", r[0])]
        print(group, len(rr), sum(r[10] < inf for r in rr),
              sum(r[11] < r[10] for r in rr),
              sum(r[12] != "-" and r[10] < r[12] for r in rr),
              sum(r[9] for r in rr), sum(r[13] for r in rr))
    print("PASS")


if __name__ == "__main__":
    main()
