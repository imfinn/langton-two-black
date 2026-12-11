#!/usr/bin/env python3
"""Independently check all integer inequalities in the five-row data."""
from functools import lru_cache
from pathlib import Path
from sys import argv

INF = 10**9

def rows(path):
    with path.open(encoding="ascii") as f:
        return [tuple(map(int, line.split())) for line in f]

def symbol(x,z):
    assert 0 <= x < 5 and 0 <= z < 5 and (x-z)%2 == 1
    return (x//2)*(2+x%2) + z//2

@lru_cache(None)
def single(m,x,forward):
    up = ((m >> x) & 1) != forward
    z = x + (1 if up else -1)
    if not 0 <= z < 5:
        return []
    n = m ^ (1 << x) ^ (1 << z)
    if ((m >> z) & 1) != up:
        return [(z,n,())]
    ans = []
    for i in range(x%2,5,2):
        for y,o,v in single(n,i,False):
            ans.append((y,o,(symbol(z,i),)+v))
    return ans

def check(root):
    (unit,cap,slack,cutoff), = rows(root / "params.txt")
    assert unit == cap*2 and cap > 0
    tables = [rows(root / f"DFA.{p}.txt") for p in (0,1)]
    for p,table in enumerate(tables):
        assert len(table) >= 2 and table[1][0] <= 0 <= table[1][1]
        for s,row in enumerate(table):
            assert len(row) == 14
            h,l = row[:2]
            if s:
                assert l-h <= slack
            for i in range(6):
                z,add = row[2+2*i:4+2*i]
                if z:
                    assert s and 0 < z < len(table)
                    assert l+unit <= table[z][1]+add
        print(f"parity {p}: checked {len(table):,} automaton rows")
    for p,D in enumerate(tables):
        T = rows(root / f"Product.{p}.txt")
        assert len(T) >= 32
        for m in range(32):
            assert T[m][:5] == (m,-1,1,1,1)
            assert T[m][5:7] == (0,0)
        other = tables[1-p]
        checks = 0
        for row in T:
            m,y,a,b,c,X,Y = row[:7]
            assert 0 <= m < 32 and (y==-1 or (0<=y<5 and y%2!=p))
            assert 0<a<len(D) and 0<b<len(other) and 0<c<len(other)
            assert X+D[a][0]-other[c][0] <= cap or (Y!=INF and Y+D[a][0]<=cutoff)
            ptr = 7
            for x in range(p,5,2):
                B = b if y == -1 else other[b][2+2*symbol(y,x)]
                if not B:
                    continue
                for z,n,u in single(m,x,True):
                    C = c
                    cost = 0
                    for j in u:
                        cost += other[C][3+2*j]
                        C = other[C][2+2*j]
                        if not C:
                            break
                    if not C:
                        continue
                    i = symbol(x,z)
                    A,g = D[a][2+2*i:4+2*i]
                    assert A and 0 <= row[ptr] < len(T)
                    r = T[row[ptr]]
                    ptr += 1
                    assert r[:5] == (n,z,A,B,C)
                    assert X+g-cost <= r[5]
                    assert r[6]==INF or (Y!=INF and Y+g<=r[6])
                    checks += 1
            assert ptr==len(row)
        print(f"parity {p}: checked {len(T):,} product rows and {checks:,} valid transitions")
    print(f"unit={unit}, cap={cap}, slack={slack}, cutoff={cutoff}")
    print("seam additive term before incomplete endpoints:", (slack+cutoff)//cap)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions to check the certificate")
    check(Path(argv[1] if len(argv)>1 else "."))
