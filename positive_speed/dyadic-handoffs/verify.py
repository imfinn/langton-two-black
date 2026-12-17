"""Independent witness replay. The input contains no steering bits for the ant."""
from bisect import bisect_right
from collections import Counter
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions")


def verify(rec):
    r=rec["report"]
    starts=rec["starts"]
    names=rec["pass_names"]
    assert sorted(set(starts))==starts and starts[0]==0 and starts[-1]<r["steps"]
    ink={complex(x,y) for x,y in rec["initial_black"]}
    assert len(ink)==r["seed_size"]
    p=0j
    heading=1j
    last={}
    edges=[]
    def name(t):
        return names[bisect_right(starts,t)-1]
    for t in range(r["steps"]):
        black=p in ink
        if p in last:
            assert last[p][1]!=black
            if black:
                w=last[p][0]
                edges.append([w,t,int(p.real),int(p.imag),name(w)+name(t)])
        last[p]=(t,black)
        heading*=1j if black else -1j
        ink.symmetric_difference_update((p,))
        p+=heading
    edges.sort()
    assert rec["versions"]==edges
    assert r["holes"]==r["steps"]-2*len(edges)
    assert Counter(e[-1] for e in edges)==r["payments"]
    for axis in (2,3):
        peak=max(max(Counter(e[axis] for e in edges if e[0]<t<=e[1]).values(),default=0)
                 for t in range(r["steps"]+1))
        assert peak==r["caps"][axis-2]
    for R in (0,1):
        lengths=[]
        for w,v,x,y,_ in edges:
            lengths.append(1+max((l for l,(a,b,u,t,_) in zip(lengths,edges)
                                  if a<w<b<v and (abs(x-u)>R or abs(y-t)>R)),default=-1))
        depth=max(lengths,default=0)
        assert (depth>=4)==(r["max_bottleneck_by_path_length"][3]>R)
        if R==1:
            assert depth<4
            print(rec['kind'],rec['scale'],r['steps'],'calls,',len(edges),'versions, depth',depth)


if __name__=='__main__':
    for rec in json.loads(Path(__file__).with_name('witnesses.json').read_text()):
        verify(rec)
