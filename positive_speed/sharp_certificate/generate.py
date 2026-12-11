#!/usr/bin/env python3
"""Rebuild the full excursion certificate from its two weighted automata.

Run with Python 3.9 or later. Only the standard library is required.
"""
from collections import deque
from pathlib import Path
import sys
import zlib

from check import INF, check, rows, single, symbol

ROOT = Path(__file__).resolve().parent


def automata(dst):
    """Unpack weighted DFA tables. Column 0 holds H, column 1 holds L."""
    for p in (0, 1):
        name = f"DFA.{p}.txt"
        (dst/name).write_bytes(zlib.decompress((ROOT/(name+".zlib")).read_bytes()))
    (dst/"params.txt").write_bytes((ROOT/"params.txt").read_bytes())
    return [rows(dst/f"DFA.{p}.txt") for p in (0, 1)]


def monitor(D, T, p):
    """Breadth-first product of a column, a main reader and two side readers."""
    queue = [(m, -1, 1, 1, 1) for m in range(32)]
    ids = {item: i for i, item in enumerate(queue)}
    graph = []
    for m, y, a, b, c in queue:
        moves = []
        for x in range(p, 5, 2):
            B = b if y == -1 else T[b][2 + 2*symbol(y, x)]
            if not B:
                continue
            for z, n, word in single(m, x, True):
                C, emitted = c, 0
                for letter in word:
                    emitted += T[C][3 + 2*letter]
                    C = T[C][2 + 2*letter]
                    if not C:
                        break
                if not C:
                    continue
                i = symbol(x, z)
                A, weight = D[a][2 + 2*i:4 + 2*i]
                if not A:
                    raise ValueError("The projected language fails closure")
                item = n, z, A, B, C
                if item not in ids:
                    ids[item] = len(queue)
                    queue.append(item)
                moves.append((ids[item], weight-emitted, weight))
        graph.append(moves)
    return queue, graph


def reaches_cycle(graph, reverse=False):
    """Remove sinks repeatedly. Reverse edges to characterize cycle descendants."""
    degree = [0]*len(graph)
    incoming = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j, _, _ in row:
            x, y = (j, i) if reverse else (i, j)
            degree[x] += 1
            incoming[y].append(x)
    sinks = [i for i, n in enumerate(degree) if n == 0]
    for y in sinks:
        for x in incoming[y]:
            degree[x] -= 1
            if degree[x] == 0:
                sinks.append(x)
    return degree


def split(graph):
    """Distinguish the finite paths bypassing every recurrent component.

    The extra bit remains set while a path could still reach a cycle.
    Once a path has crossed a cycle, the bit stays set even on its way
    out. The other paths have bounded length and a finite second credit.
    """
    pre = reaches_cycle(graph)
    post = reaches_cycle(graph, True)
    states = [(i, bool(pre[i])) for i in range(32)]
    ids = {key: i for i, key in enumerate(states)}
    result = []
    for i, active in states:
        moves = []
        for j, x, y in graph[i]:
            key = j, bool(active and (pre[j] or post[i]))
            if key not in ids:
                ids[key] = len(states)
                states.append(key)
            moves.append((ids[key], x, y))
        result.append(moves)
    return states, result, [bool(active and post[i]) for i, active in states]


def longest(graph, field, unlimited):
    """Maximal cumulative edge cost at each vertex. The table is checked later."""
    queue = deque(range(32))
    waiting = set(queue)
    best = [None]*len(graph)
    for i in queue:
        best[i] = 0
    while queue:
        i = queue.popleft()
        waiting.remove(i)
        for edge in graph[i]:
            j = edge[0]
            if unlimited and unlimited[j]:
                continue
            candidate = best[i] + edge[field]
            if best[j] is None or candidate > best[j]:
                best[j] = candidate
                if j not in waiting:
                    queue.append(j)
                    waiting.add(j)
    return [INF if value is None else value for value in best]


def generate(dst):
    dst.mkdir(parents=True, exist_ok=True)
    tables = automata(dst)
    for p, table in enumerate(tables):
        records, graph = monitor(table, tables[1-p], p)
        states, product, unlimited = split(graph)
        del graph
        X = longest(product, 1, None)
        Y = longest(product, 2, unlimited)
        with (dst/f"Product.{p}.txt").open("w", encoding="ascii", newline="\n") as f:
            for i, (j, _) in enumerate(states):
                print(*records[j], X[i], Y[i], *(e[0] for e in product[i]), file=f)
        del records, product, states, unlimited, X, Y


if __name__ == "__main__":
    destination = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"generated"
    generate(destination)
    check(destination)
