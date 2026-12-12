"""Replay the three-column driven histories with the ordinary ant rule.

Only the driver is artificial. When the ant steps out at x=3, put it
back at x=2 on the next specified row, heading west. All paint survives.
"""
import sys

SOURCE = (2, 2, 0, 4, 4, 2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 6, 4, 4)
SINK = tuple(7 - y for y in SOURCE)
UPPER = (("----", "----"), ("-++-", "-+--"))
LOWER = (("+--+", "++-+"), ("++++", "++++"))
DIRECTIONS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def paint(m, word):
    """Convert the two bands of four-row blocks to physical black bits."""
    columns = [
        "-" + "".join(LOWER[b][x] for b in word) + "-" * (2*m + 1)
        + "".join(UPPER[b][x] for b in word)
        for x in range(2)
    ]
    columns.append("+" * (8*m + 1) + "-" * (10*m + 1))
    return [[(c == "+") ^ bool((x+y) % 2) for y, c in enumerate(col)]
            for x, col in enumerate(columns)]


def replay(m):
    assert m >= 1
    height = 18*m + 2
    word = [0]*m + [1]*m
    board = paint(m, word)
    count = steps = 0

    def request(row):
        nonlocal count, steps
        assert row % 2 == 0
        x, y, heading = 2, row, 2
        for _ in range(22):
            assert 0 <= x < 3 and 0 <= y < height
            heading = (heading + (1 if board[x][y] else -1)) % 4
            board[x][y] = not board[x][y]
            dx, dy = DIRECTIONS[heading]
            x, y = x + dx, y + dy
            steps += 1
            if x == 3:
                assert heading == 0 and y % 2 == 1
                count += 1
                return
        raise AssertionError("request failed to return in 22 steps")

    def swap_blocks(left, holes, particles):
        # Exchange a run of minuses and a following run of pluses.
        for j in range(particles):
            for edge in reversed(range(left+j, left+j+holes)):
                request(edge + edge % 2)

    for j in range(m):
        for i in reversed(range(j, m+j)):
            assert word[i:i+2] == [0, 1]
            for row in SINK:
                request(1 + 4*i + row)
            for row in SOURCE:
                request(10*m + 2 + 4*i + row)
            swap_blocks(5 + 4*i, 4, 4*(2*m-i-2))
            swap_blocks(8*m - 3, 4 + (2*m + 1 + 4*i), 4)
            word[i:i+2] = [1, 0]
            assert board == paint(m, word)
    assert word == [1]*m + [0]*m
    assert count == m*m*(40*m + 24)
    return height, count, steps


if __name__ == "__main__":
    for size in (list(map(int, sys.argv[1:])) or [1, 2, 3, 5, 10, 20]):
        n, queries, moves = replay(size)
        print(f"height {n:4}   {queries:9,} requests   {moves:9,} ant steps")
