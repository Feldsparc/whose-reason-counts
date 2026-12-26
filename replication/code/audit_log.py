"""Independent check of path completeness, legality, determinism and stopping."""
import csv
from itertools import product, groupby
from pathlib import Path

BASE = Path(__file__).resolve().parent


def read(name):
    with (BASE / name).open() as f:
        return list(csv.DictReader(f))


def verify(case, rows):
    menu = case["menu"].split("/")
    order = [s.split("<") for s in case["order"].split()]
    groups = case["groups"]
    grades = "0123456789"[:int(case["grades"])]
    t, e = int(case["errors"]), int(case["losses"])
    worlds = {"".join(w) for w in product(grades, repeat=len(groups))
              if all(w[int(i)] <= w[int(j)] for i, j in order)}
    assert len(worlds) == int(case["worlds"])
    assert worlds == {r["world"] for r in rows}
    # Actions including terminal output must be functions only of received history.
    decisions = {}
    depth = 0
    branches = 0
    for w, block in groupby(rows, key=lambda r: r["world"]):
        truth = [min(w[int(i)] for i in p) for p in menu]
        answer = "".join(min(w[i] for i, j in enumerate(groups) if j == s)
                         for s in sorted(set(groups)))
        seen, required = set(), {""}
        for r in block:
            z = r["id_reply_pairs"]
            assert len(z) % 2 == 0
            wrong = lost = 0
            depth = max(depth, len(z)//2)
            for k in range(0, len(z), 2):
                prefix, j, reply = z[:k], z[k], z[k+1]
                assert decisions.setdefault(prefix, j) == j
                true = truth[int(j)]
                allowed = (grades if wrong < t else true) + ("x" if lost < e else "")
                assert reply in allowed
                if prefix not in seen:
                    required.update(prefix+j+y for y in allowed)
                    seen.add(prefix)
                lost += reply == "x"
                wrong += reply not in ("x", true)
            assert z not in seen and answer == r["output"]
            seen.add(z)
            assert decisions.setdefault(z, "stop"+answer) == "stop"+answer
            assert (wrong, lost) == (int(r["errors"]), int(r["losses"]))
        assert seen == required
        branches += len(seen)
    assert depth == int(case["adaptive"])
    return branches


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    cases = read("cases.csv")
    logs = read("paths.csv")
    indexed = {int(i): list(g) for i, g in groupby(logs, key=lambda r: r["case"])}
    visited = 0
    for i, case in enumerate(cases, 1):
        block = indexed.get(i, [])
        assert len(block) == int(case["paths"])
        if block:
            visited += verify(case, block)
    assert sum(int(c["paths"]) for c in cases) == len(logs)
    print("independent trie audit PASS", len(indexed), "cases", visited, "world-prefixes")
