"""Independent arithmetic for the main comparisons. No study imports."""
from collections import Counter
import csv
from itertools import combinations
from pathlib import Path


def read(name):
    with (Path(__file__).resolve().parent / "replication" / "code" / name).open(
            encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def ordinary(scopes):
    panels = [set(s) for s in scopes.split("/")]
    universe = set.union(*panels)
    return next(n for n in range(1, len(panels)+1)
                if any(set.union(*choice) == universe for choice in combinations(panels, n)))


def triangle(demand):
    return (3*demand + 1)//2


def main():
    cases = read("cases.csv")
    extra = read("extensions.csv")
    assert len(cases) == 319 and sum(r["batch"] != "inf" for r in cases) == 185
    assert sum(int(r["paths"]) for r in cases) == 20928
    assert len(extra) == 2035
    simple = {r["menu"]: r for r in cases if r["family"] == "renew"}
    rows = [r for r in extra if r["family"] == "simple"]
    assert len(simple) == len(rows) == 115 and set(simple) == {r["instance"] for r in rows}
    savings = Counter()
    for row in rows:
        base = simple[row["instance"]]
        separate = 2*ordinary(base["menu"])+1
        assert (row["fixed"], row["adaptive"], int(row["separate"])) == (
            base["batch"], base["adaptive"], separate)
        savings[separate-int(base["adaptive"])] += 1
    assert savings == {0: 107, 1: 8}
    vectors = [r for r in extra if r["family"] == "vector"]
    assert len(vectors) == 4 and {(r["alphabet"], r["losses"]) for r in vectors} == {
        ("2", "0"), ("2", "1"), ("3", "0"), ("3", "1")}
    for row in vectors:
        e = int(row["losses"])
        assert tuple(int(row[k]) for k in ("fixed", "separate", "adaptive")) == (
            2*triangle(3+e), 4*triangle(1)+1+e, 2*triangle(2)+1+e)
    links = [r for r in extra if r["family"] == "adoption"]
    expected = {"hidden": ("inf", "inf")}
    for rule, count in (("free", 2), ("joint", 1), ("judge", 1), ("both", 0)):
        expected[rule] = (str(count*triangle(3)+3), str(count*triangle(2)+3))
    assert len(links) == 5
    assert {r["instance"]: (r["fixed"], r["adaptive"]) for r in links} == expected
    families = [r for r in extra if r["family"] == "families"]
    budgets = {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)}
    for alphabet, size in (("2", 7), ("3", 8)):
        found = [(int(r["instance"]), int(r["errors"]), int(r["losses"]))
                 for r in families if r["alphabet"] == alphabet]
        assert len(found) == len(set(found)) and set(found) == {
            (mask, t, e) for mask in range(1, 2**size) for t, e in budgets}
    print("Independent counts agree for 115 menus, four vector cases and five adoption rules.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
