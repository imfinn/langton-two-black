"""Pack proposed automata and successor hints. Lean rechecks every field."""
from functools import lru_cache
from pathlib import Path
import sys

@lru_cache(None)
def call(mask, x, d):
    y = x + (1 if d != (mask >> x & 1) else -1)
    if not 0 <= y < 5:
        return ()
    out = (y > x) == (mask >> y & 1)
    nxt = mask ^ (1 << x) ^ (1 << y)
    if not out:
        return ((nxt, y, ()),)
    return tuple((last, z, ((y, u),) + w)
                 for u in range(x % 2, 5, 2)
                 for last, z, w in call(nxt, u, False))

def digit(p, x, z):
    return x // 2 * (2 + p) + z // 2

def options(p, m):
    for x in range(p, 5, 2):
        for n, z, w in call(m, x, True):
            yield (x, z, n, tuple(digit(1-p, a, b) for a, b in w))

def rows(path):
    with path.open() as src:
        for line in src:
            yield tuple(map(int, line.split()))

def pack(values):
    assert all(0 <= v < (1 << 24) for v in values)
    # Leading zero slots are unnecessary.
    out = bytearray()
    for v in reversed(values):
        out.extend((48 + (v >> 18), 48 + (v >> 12 & 63), 48 + (v >> 6 & 63), 48 + (v & 63)))
    return out.lstrip(b'0') + b'\n'

def emit(src, dest):
    dest.mkdir(parents=True, exist_ok=True)
    data = [list(rows(src/f'DFA.{p}.txt')) for p in (0,1)]
    bias = 1 << 23
    for p in (0, 1):
        states = data[p]
        opp = data[1-p]
        with (dest/f'dfa{p}.txt').open('wb') as out:
            for row in states:
                assert len(row) == 14
                assert row[1] == 0
                transitions = []
                for target, cost in zip(row[2::2], row[3::2]):
                    assert 0 <= target < 65536
                    assert not target or 4 <= cost < 260
                    transitions.append(target + ((cost-4) << 16) if target else 0)
                out.write(pack([row[0], *transitions]))
        path = src/f'Product.{p}.txt'
        keys = [row[:5] for row in rows(path)]
        choices = [list(options(p,m)) for m in range(32)]
        assert sum(map(len,choices)) == 188
        hits = 0
        with (dest/f'product{p}.txt').open('wb') as out:
            for idx,(m,y,a,b,c,X,Y,*nexts) in enumerate(rows(path)):
                ids = {keys[i]: i for i in nexts}
                if idx<32:
                    assert (m,y,a,b,c) == (idx,-1,1,1,1)
                hints = []
                for x,z,n,word in choices[m]:
                    b1 = b if y==-1 else opp[b][2+2*digit(1-p,y,x)]
                    c1 = c
                    if b1:
                        for d in word:
                            c1 = opp[c1][2+2*d]
                            if not c1:
                                break
                    if not b1 or not c1:
                        hints.append(0)
                        continue
                    a1 = states[a][2+2*digit(p,x,z)]
                    hints.append(ids[n,z,a1,b1,c1])
                    hits += 1
                out.write(pack([m,y+1,a,b,c,X+bias,0 if Y==10**9 else Y+bias]+hints))
        print(f'{p}: {len(states)} DFA states, {len(keys)} product rows, {hits} transitions')
        del keys

if __name__ == '__main__':
    emit(Path(sys.argv[1]), Path(sys.argv[2]))
