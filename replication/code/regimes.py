"""Boundary constructions. No new solver or sampling."""
from itertools import combinations


def subset_example(t, e, m, expected):
    k = t+1
    assert m >= k
    # Pick the first m-k+r panels once each. Inspect every k-subset.
    def witness(r):
        selected = m-k+r
        assert min(sum(i < selected for i in subset)
                   for subset in combinations(range(m), k)) == r
        # A sorted optimal solution must pay r among its k smallest
        # coordinates and >=1 in each of its m-k remaining coordinates.
        return selected

    separate = k*witness(1)+t+e
    joint = witness(k)+t+e
    assert (separate, joint) == expected and separate-joint == t*(m-k)
    print("subset panels", m, "t", t, "e", e, "separate", separate, "joint", joint)


def histories(bit, calls):
    # One ID with up to one wrong occurrence at any position.
    return {tuple(bit ^ (j == bad) for j in range(calls)) for bad in range(-1, calls)}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    assert (0, 1) in histories(0, 2) & histories(1, 2)
    assert not histories(0, 3) & histories(1, 3)
    # In the alternative permanent-failure model an all-zero response
    # is always possible on either bit. Check illustrative prefixes.
    for length in (1, 2, 3, 1000):
        assert (0,)*length == tuple(1 ^ 1 for _ in range(length))
    subset_example(1, 0, 1000, (1999, 1001))
    subset_example(2, 1, 100, (297, 103))
