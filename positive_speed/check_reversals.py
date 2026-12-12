#!/usr/bin/env python3
"""Numerical checks of the signed reversal estimate in TwinReversal.lean.

Each run is an ordinary first exit. The second family is experimental.
Only the first family is used to prove the asymptotic counterexample.
"""
from check_twin_stack import DX, DY, E, W, S, seed


def other_stack(n, layers):
    """Four-column repeated pattern. Alternating reflections line up the phases."""
    assert n >= 1 and layers >= 1
    masks = [57, 78, 27, 47] * (n + 1) + [15, 57, 9] + [50, 3, 62, 14] * (n + 1) + [44]
    width = len(masks)
    levels = [0]
    for i in range(layers - 1):
        levels.append(levels[-1] + (9 if i % 2 == 0 else 11))
    side = max(levels[-1] + 7, width + 4)
    board = bytearray(side * side)
    for h in range(layers):
        def index(x, y):
            u = 2 + x if h % 2 == 0 else width + 1 - x
            v = levels[h] + y
            assert 0 <= u < side and 0 <= v < side
            return u + side * v

        for x, mask in enumerate(masks):
            for y in range(7):
                board[index(x, y)] = ((mask >> y) & 1) ^ (h % 2)
        if h:
            x, y, d = -1, 4, W
            gap = levels[h] - levels[h - 1]
            for nxt in [S, W, S, E] * (gap // 2) + [S, E]:
                assert -2 <= x < 0
                board[index(x, y)] = int(nxt == (d + 1) % 4) ^ (h % 2)
                d = nxt
                x, y = x + DX[d], y + DY[d]
            assert x == 0 and y + gap == 4
    # Route the last layer out through the left margin.
    board[1 + side * 4] = 0
    board[1 + side * 5] = 1
    board[side * 5] = 0
    board[side * 6] = 1
    return board, 2 if layers % 2 == 0 else width + 1, levels[-1] + 4, side, E if layers % 2 == 0 else W


def residual(levels, radius):
    """Pair opposite drops in increasing level order, using their midpoints."""
    rows = [pair[:] for pair in levels]
    a = b = 0
    while a < len(rows) and b < len(rows):
        if not rows[a][0] or a < b - radius:
            a += 1
            continue
        if not rows[b][1] or b < a - radius:
            b += 1
            continue
        assert abs(a - b) <= radius
        m = min(rows[a][0], rows[b][1])
        rows[a][0] -= m
        rows[b][1] -= m
    assert all(min(pair) == 0 for pair in rows)
    return 2 * sum(map(sum, rows))


def replay(label, state):
    board, x, y, side, d = state
    counts = [[[0, 0] for _ in range(2 * side)] for _ in range(2)]
    t = 0
    while True:
        i = x + y * side
        nxt = (d + 2 * board[i] - 1) % 4
        u, v = x + DX[nxt], y + DY[nxt]
        board[i] ^= 1
        t += 1
        if not (0 <= u < side and 0 <= v < side):
            break  # Exclude the last turn, as in Reversal.time_bound.
        p = DX[d] - DX[nxt]
        q = DY[d] - DY[nxt]
        if p == q:
            counts[0][x + y][p == 1] += 1
        else:
            counts[1][x - y + side][p == 1] += 1
        x, y, d = u, v, nxt
    results = []
    for levels in counts:
        same, near = residual(levels, 0), residual(levels, 1)
        assert near <= same
        assert abs(2 * sum(map(sum, levels)) - (t - 1)) <= side**2
        assert t <= 1 + 4 * side + side**2 + 2 * side * near
        results.extend([same, near])
    print(label, side, t, *results)
    return t, *results


if __name__ == "__main__":
    print("pattern N t same_plus adjacent_plus same_minus adjacent_minus")
    for n in (2, 4, 8, 16, 32, 64):
        side = max(4 * n + 11, 10 * (n // 2))
        result = replay("two", (*seed(n, n // 2, side), side, W))
    assert result == (5581679, 35084, 17472, 35112, 17476)
    for n in (2, 4, 8, 12, 16, 24, 32, 40):
        result = replay("four", other_stack(n, n))
    assert result == (6778382, 1076544, 18284, 1076346, 18286)
