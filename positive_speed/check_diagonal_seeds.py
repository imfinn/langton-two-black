"""Replay diagonal witnesses and fold each path across its first exit edge.

The argument of the optional CSV contains rows from check_diagonal_search.cpp.
Bits follow increasing x on each row, with row zero first. The first t-1
turns contribute to the visit counts. The step onto the exterior counts for t.
"""
from collections import Counter
import csv
from pathlib import Path
import sys


def walk(ink, start, side, limit=None):
    x, y = start
    dx, dy = 1, 0
    path = []
    while 0 <= x < side and 0 <= y < side and (limit is None or len(path) < limit):
        path.append((x, y))
        if (x, y) in ink:
            ink.remove((x, y))
            dx, dy = -dy, dx
        else:
            ink.add((x, y))
            dx, dy = dy, -dx
        x, y = x + dx, y + dy
    return path, (x, y)


def check(n, y, bits, counts):
    assert len(bits) == n*n and set(bits) <= {"0", "1"}
    initial = {(i % n, i // n) for i, b in enumerate(bits) if b == "1"}
    final = initial.copy()
    path, (u, v) = walk(final, (0, y), n, counts[0]+1)
    assert not (0 <= u < n and 0 <= v < n)
    plus = Counter(a+b for a, b in path[:-1])
    minus = Counter(a-b for a, b in path[:-1])
    assert (len(path), max(plus.values()), max(minus.values()), minus[0]) == counts

    # Complement the final colors and reflect them into the neighboring box.
    def reflect(p):
        a, b = p
        if u == -1:
            return -1-a, b
        if u == n:
            return 2*n-1-a, b
        if v == -1:
            return a, -1-b
        assert v == n
        return a, 2*n-1-b

    def translated(p):
        a, b = p
        return a + n*(u == -1), b + n*(v == -1)

    other = {reflect((x, z)) for x in range(n) for z in range(n) if (x, z) not in final}
    joined = {translated(p) for p in initial | other}
    doubled, _ = walk(joined, translated((0,y)), 2*n, 2*len(path))
    expected = path + [reflect(p) for p in reversed(path)]
    assert doubled == [translated(p) for p in expected]
    return plus, minus


if __name__ == "__main__":
    ten = "0010011110000000011111010011101001001100101100101000001001000001101100011011101011011001010011010010"
    # Separate example from the earlier search, also checked in Lean.
    ink = {(i%10, i//10) for i, c in enumerate(ten) if c == "1"}
    trace, _ = walk(ink, (0,8), 10, 595)
    center = sum(x == y for x,y in trace[:-1])
    plus, minus = check(10, 8, ten, (594, 101, 104, center))
    assert plus[10] == 101 and minus[-1] == 104
    source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("diagonal-seeds.csv")
    with source.open() as f:
        samples = list(csv.DictReader(f))
    assert samples
    for row in samples:
        values = tuple(int(row[q]) for q in ("t", "plus", "minus", "center"))
        plus, minus = check(int(row["N"]), int(row["y"]), row["bits"], values)
        if source.name == "diagonal-seeds.csv" and row["N"] == "12" and row["objective"] == "center":
            assert values[0] == 899 and plus[13] == 85 and minus[0] == 155
    print(f"Verified {len(samples)+1} runs, diagonal counts, and forward/reverse paths.")
