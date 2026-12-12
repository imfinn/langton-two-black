#!/usr/bin/env python3
"""Independent first-exit replay of a stack of seven-row tiles.

The top row has the highest y-coordinate. Each start uses a single board
and a single ant. After construction the simulator performs only ordinary
unit updates and stops on the first landing outside the square.
"""
from __future__ import annotations

E, N, W, S = range(4)
DX, DY = (1, 0, -1, 0), (0, 1, 0, -1)


def seed(n: int, layers: int, side: int) -> tuple[bytearray, int, int]:
    assert n >= 1 and layers >= 1
    masks = [66, 60] * (n + 1) + [78, 30, 63] + [38, 84] * n + [56, 81, 81]
    width = len(masks)
    assert width == 4 * n + 8
    assert side >= max(width + 3, 10 * layers - 3)
    board = bytearray(side**2)
    links = set()
    for i in range(layers):
        y0 = 10 * i
        for x, col in enumerate(masks):
            for j in range(7):
                assert (x, y0 + j) not in links
                board[x + (y0 + j) * side] = (col >> j) & 1
        if i:
            x, y, d = width // 2, y0 - 1, S
            for direction in [E, S, E, N] * (n + 2) + [E, S, E, S, W, S, W, S, W]:
                assert 0 <= x < side and 0 <= y < side
                assert (x, y) not in links
                assert x >= width or y0 - 4 < y < y0
                links.add((x, y))
                assert (direction - d) % 2 == 1
                board[x + y * side] = int(direction == (d + 1) % 4)
                d = direction
                x, y = x + DX[d], y + DY[d]
            assert (x, y, d) == (width - 1, y0 - 5, W)
    return board, width - 1, 10 * (layers - 1) + 5


def simulate(n: int, layers: int, side: int) -> tuple[int, int, int]:
    board, x, y = seed(n, layers, side)
    d = W
    t = 0
    a = b = -1
    hits = [0, 0]
    while 0 <= x < side and 0 <= y < side:
        i = x + y * side
        c = board[i]
        if a == c:
            hits[c] += 1
        a, b = b, c
        board[i] ^= 1
        d = (d + (1 if c else -1)) % 4
        x, y = x + DX[d], y + DY[d]
        t += 1
    assert (x, y, d) == (2 * n + 4, -1, S)
    expected = (40 * n**2 + 160 * n + 83) * layers + (4 * n + 17) * (layers - 1)
    assert t == expected
    assert hits[0] == (8 * n**2 + 44 * n + 23) * layers + 3 * (layers - 1)
    assert hits[1] == (8 * n**2 + 40 * n + 24) * layers + 2 * (layers - 1)
    return t, hits[0], hits[1]


if __name__ == "__main__":
    print("n layers side exit_time WW BB")
    for n in (1, 2, 3, 4, 5, 8, 12, 20, 32, 48):
        for layers in sorted({1, n}):
            side = 10 * (n + 1)
            t, ww, bb = simulate(n, layers, side)
            print(n, layers, side, t, ww, bb)
    # Fill the square more densely by matching its side to the tile width.
    for k in (1, 2, 3, 5, 10):
        n, layers, side = 5 * k, 2 * k + 2, 20 * k + 20
        t, ww, bb = simulate(n, layers, side)
        print(n, layers, side, t, ww, bb)
    # Exercise both floor functions in the all-sizes theorem.
    for side in (15, 16, 19, 20, 25, 47, 75, 76, 79, 80, 81, 100, 150, 211):
        n, layers = (side - 11) // 4, side // 10
        t, ww, bb = simulate(n, layers, side)
        assert (side - 9) ** 3 <= 4 * t
        assert (side - 9) ** 3 <= 10 * (ww + bb)
        if side >= 76:
            assert side**3 <= 40 * min(ww, bb)
        print(n, layers, side, t, ww, bb)
