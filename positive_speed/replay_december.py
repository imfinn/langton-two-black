"""Finite cross-checks for the December Lean results, using only Python 3.

Run without -O. The checks use a direct simulation independent of the Lean
replay engine. They do not prove the universal statements or infinite tails.
"""
from pathlib import Path
import random
import re

HERE = Path(__file__).resolve().parent
MOVES = ((0, 1), (1, 0), (0, -1), (-1, 0))


def run(seed, steps, heading=0):
    x = y = 0
    ink = set(seed)
    seen = set()
    reads = []
    first_black = 0
    for n in range(1, steps + 1):
        point = x, y
        black = point in ink
        if point not in seen:
            first_black += black
            seen.add(point)
        if black:
            ink.remove(point)
        else:
            ink.add(point)
        reads.append("1" if black else "0")
        heading = (heading + (-1 if black else 1)) % 4
        dx, dy = MOVES[heading]
        x, y = x + dx, y + dy

        r = len(seen)
        assert 2 * abs(r - 2 * first_black) <= n + 7
        assert r <= (n + 7) // 2 + 2 * len(seed)
        bound = 2 * (n - 2 * r) + 169 * len(seed) + 231
        assert abs(x) + abs(y) <= bound and n <= bound * bound
    return "".join(reads), len(seen)


def check_discovery():
    for k in range(101):
        _, r = run({(0, 2 * i) for i in range(1, k + 1)}, 8 * k + 13, 1)
        assert r == 6 * k + 10
    rng = random.Random(0)
    for k in range(32):
        seed = {(rng.randint(-10, 10), rng.randint(-10, 10)) for _ in range(k)}
        run(seed, 8192, k % 4)
    print("Discovery checks passed on 101 equality examples and 32 other seeds.")


def check_orbits():
    source = (HERE / "Langton/MarkersWord.lean").read_text(encoding="utf-8")
    reference = re.search(r'bits "([01]{104})"', source)[1]
    legal = {(reference * 2)[i:i + 10] for i in range(104)}
    assert len(legal) == 84
    cases = [
        ([], 15000, 4542, 8),
        ([(7, 7)], 120000, 56163, 95),
        ([(-36, -11), (-2, -58)], 280000, 146154, 11),
    ]
    for seed, n, count, phase in cases:
        reads, _ = run(seed, n + 1040)
        assert reads[n:] == (reference * 11)[phase:phase + 1040]
        assert sum(reads[t:t + 10] not in legal for t in range(n)) == count
        print(f"Matched {count} defect starts before {n} and ten standard cycles.")

    text = (HERE / "MARKERS.md").read_text(encoding="utf-8")
    markers = set(re.findall(r"`([01]{5,10})`", text))
    assert len(markers) == 36
    packed = int(re.search(r"0x([a-f0-9]+)", source)[1], 16)
    word = format(packed, "02752b")[::-1]
    assert all(marker in word for marker in markers)
    for j in (0, 3, 17):
        base = [(-399, -372), (-600, -579), (-200, -217)]
        seed = {(x - 20 * j, y - 20 * j) for x, y in base}
        start = 167037 + 4160 * j
        length = 22603 + 2752 * j
        end = 229376 + 6912 * j
        reads, _ = run(seed, end + 1040)
        assert reads[start:start + length] == (word * (j + 9))[:length]
        assert reads[end:] == (reference * 11)[29:29 + 1040]
        windows = (reads[t:t + 10] for t in range(start, start + (j + 8) * 2752))
        bad = [w for w in windows if w not in legal]
        assert len(bad) == 1324 * (j + 8) and len(set(bad)) == 302
        print(f"Matched wave {j}, marker coverage, defect counts and ten standard cycles.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are disabled. Run Python without -O.")
    check_discovery()
    check_orbits()
