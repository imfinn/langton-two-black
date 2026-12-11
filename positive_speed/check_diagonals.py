#!/usr/bin/env python3
"""Read the two square tables as plain data and repeat their arithmetic.

This independent check treats the leaves in textual order. Lean also
checks the actual branch selection in the tree and proves applicability
to the ant's moves. No numerical solver or third-party library is needed.
"""
from fractions import Fraction as F
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent / "Langton"


def read_rows(module):
    text = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
    table = []
    for directions, fields in re.findall(r"⟨\[([a-z,]+)\],([^\n]+)⟩", text):
        word = tuple({"false": -1, "true": 1}[s] for s in directions.split(","))
        numbers = list(map(int, re.findall(r"-?\d+", fields)))
        table.append((word, tuple(numbers[:-2]), numbers[-2:]))
    return table


def impossible(word):
    # Incoming axis is x, so the first displacement is along y.
    xy = [0, 0]
    for i in range(1, len(word) - 1):
        xy[i % 2] += word[i]
        if xy == [0, 0]:
            return i + 2 == len(word) and word[i]*word[i+1] == word[0]*word[1]
    return False


def check_table(critical):
    rows = read_rows("CriticalCertificate" if critical else "DiagonalCertificate")
    assert len(rows) == (95 if critical else 102)
    assert [r[0] for r in rows[:2]] == [(-1,), (1,)]
    forbidden = set()
    edges = rejects = zero_gain = 0
    for word, future, hints in rows:
        assert word
        if critical:
            a, b, z = future
            assert abs(a)+2*abs(b) <= 707000000 and abs(z) <= 707000000
        else:
            assert len(future) == 1 and abs(future[0]) <= 109542
        t = word[0]
        for s, hint in zip((-1, 1), hints):
            new = (s,) + word
            i, blocked = divmod(hint, 2)
            if blocked:
                assert impossible(new[:i])
                forbidden.add(new[:i])
                rejects += 1
                continue
            prefix, now, _ = rows[i]
            assert new[:len(prefix)] == prefix
            edges += 1
            if critical:
                # Work in Q[alpha] with alpha^2 = (3 alpha + 1)/2.
                x, y, h = now
                if t == 1:
                    g, j = F(b, 2), a + F(3*b, 2)
                else:
                    g, j = b-3*a, 2*a
                g -= x + s*t*12280000
                j -= y
                v = F(3, 2)**t*z - h + s*t*28
                if g == j == 0:
                    assert v >= 1
                    zero_gain += 1
                else:
                    assert v >= -50
                    assert min(g+j*F(q, 10000) for q in (17807,17808)) >= 100000
            else:
                assert F(57, 32)**t*future[0] - now[0] - 34817*s*t >= 1
    print(len(rows), "states,", edges, "priced steps,", rejects, "rejections,",
          len(forbidden), "distinct impossible prefixes")
    if critical:
        print(zero_gain, "priced steps have zero leading gain")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_table(False)
    check_table(True)
