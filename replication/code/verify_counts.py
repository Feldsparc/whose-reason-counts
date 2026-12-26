"""A separate literal transcript check for all labeled simple menus through n=3.

This check explicitly generates *received* binary words with a possible flip.
There is no distance formula, cover solver or minimax library here.
"""
from itertools import combinations, product
import csv
from pathlib import Path


def word_sets(n, panels):
    classes = [set(), set()]
    for w in product("01", repeat=n):
        answer = "".join(min(w[int(i)] for i in panel) for panel in panels)
        bag = classes[int(min(w))]
        bag.add(answer)
        for j in range(len(answer)):
            bag.add(answer[:j] + str(1 - int(answer[j])) + answer[j+1:])
    return classes


def find_batch(menu, n):
    for k in range(len(menu)+1):
        for tests in combinations(menu, k):
            left, right = word_sets(n, tests)
            if left.isdisjoint(right):
                return k
    return float("inf")


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    with Path(__file__).with_name("cases.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if r["family"] == "inventory"]
    counts = []
    for n in range(1, 4):
        expected = sum((-1)**i * len(list(combinations(range(n), i)))
                       * 2**(2**(n-i)-1) for i in range(n+1))
        group = [r for r in rows if len(r["groups"]) == n]
        assert len({r["menu"] for r in group}) == len(group) == expected
        for row in group:
            assert find_batch(row["menu"].split("/"), n) == float(row["batch"])
        counts.append(expected)
    print("word enumeration PASS", counts)


if __name__ == "__main__":
    main()
