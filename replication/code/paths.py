"""Enumerate world/transcript pairs directly from cases.csv. IDs may recur."""
import csv
import hashlib
from itertools import product
from pathlib import Path
import sys
from panels import cover, choose

ROOT = Path(__file__).resolve().parent


def records(index, r):
    groups = tuple(map(int, r["groups"]))
    menu = [tuple(map(int, x)) for x in r["menu"].split("/")]
    edges = [tuple(map(int, x.split("<"))) for x in r["order"].split()]
    alphabet, t, e = map(int, (r["grades"], r["errors"], r["losses"]))
    sources = [groups[test[0]] for test in menu]
    demand = [0 if any(j == i for _, j in edges) else t+1 for i in range(len(groups))]
    slots = cover(menu, demand)
    for world in product(range(alphabet), repeat=len(groups)):
        if any(world[i] > world[j] for i, j in edges):
            continue
        target = tuple(min(world[i] for i, s in enumerate(groups) if s == j)
                       for j in range(max(groups)+1))
        work = [((), "", 0, 0)]
        while work:
            history, trace, wrong, lost = work.pop()
            slot, value = choose(slots, sources, t, history)
            if value is not None:
                assert value == target
                assert len(history) <= len(slots)+wrong
                assert len(trace)//2 == len(history)+lost
                assert len(trace)//2 <= int(r["adaptive"])
                yield f"{index},{digits(world)},{trace},{wrong},{lost},{digits(value)}\n"
                continue
            j = slots[slot]
            assert j < 10 and alphabet < 10
            truth = min(world[i] for i in menu[j])
            for reply in [None] + list(range(alphabet)):
                if reply is None:
                    if lost < e:
                        work.append((history, trace+str(j)+"x", wrong, lost+1))
                else:
                    cost = wrong + int(reply != truth)
                    if cost <= t:
                        work.append((history + ((slot, reply),), trace+str(j)+str(reply),
                                     cost, lost))


def digits(row):
    return "".join(map(str, row))


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    data = ["case,world,id_reply_pairs,errors,losses,output\n"]
    with (ROOT / "cases.csv").open() as f:
        for i, r in enumerate(csv.DictReader(f), 1):
            if int(r["paths"]):
                before = len(data)
                data.extend(records(i, r))
                assert len(data)-before == int(r["paths"])
    assert len(set(data)) == len(data) == 20929
    raw = "".join(data).encode()
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.buffer.write(raw)
        return
    assert not sys.argv[1:] and raw == (ROOT / "paths.csv").read_bytes()
    print("terminal paths", len(data)-1, hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
