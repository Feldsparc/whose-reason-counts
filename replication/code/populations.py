"""Reconcile the instance and transcript table populations by direct counts."""
from csv import DictReader
from pathlib import Path
from collections import Counter

root = Path(__file__).resolve().parent
with (root / "cases.csv").open() as f:
    cases = list(DictReader(f))
with (root / "paths.csv").open() as f:
    paths = Counter(int(r["case"]) for r in DictReader(f))
inputs = "groups menu grades errors losses once target order".split()
keys = {tuple(r[c] for c in inputs) for r in cases}
print("cases.csv data rows", len(cases), "distinct serialized inputs", len(keys))
assert (len(cases), len(keys)) == (319, 313)
counts = Counter()
for i, r in enumerate(cases, 1):
    kind = "stock" if r["once"] == "1" else ("links" if r["family"] == "chain" else "renewable")
    feasible = r["adaptive"] != "inf"
    counts[kind, feasible] += 1
    assert paths[i] == int(r["paths"])
    assert (i in paths) == (kind == "renewable" and feasible)
for kind in ("stock", "links", "renewable"):
    print(kind, "feasible", counts[kind, True], "infeasible", counts[kind, False])
n = sum(r["once"] == "1" and r["errors"] == "1" and r["grades"] == "2"
        and r["losses"] == "0" and not r["order"] and set(r["groups"]) == {"0"}
        for r in cases)
print("Theorem 3 scope", n, "rows")
print("paths.csv represented case IDs", len(paths), "terminal rows", sum(paths.values()))
assert (n, len(paths), sum(paths.values())) == (183, 125, 20928)
