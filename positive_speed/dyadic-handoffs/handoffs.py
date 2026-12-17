"""Native finite k=4 handoff tests. Python 3.9+, no dependencies. Run without -O."""
import json
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O: all verification uses assertions.")

# N, E, S, W. The ant flips the departure square after observing its old bit.
DIR = 'NESW'
VEC = [(0,1),(1,0),(0,-1),(-1,0)]
SCALES = (2, 4, 8)
TILES = [('001011011001','00110101'), ('011001001011','00110101'),
         ('010010000101','01010011'), ('100100001010','10100110')]
RANK = {'ih':0, 'ij':1, 'rj':2, 'rr':0, 'jj':2}
SITES = {'ih':[(2,-1),(3,-1)], 'ij':[(0,0),(1,0)], 'rj':[(0,2),(-1,2)],
         'rr':[(0,3)], 'jj':[(1,1)]}


def reverse(w):
    return ''.join('1' if c=='0' else '0' for c in reversed(w))


def four(tiles):
    a,h,r,b = [''.join(x if t else y for t in tiles) for x,y in TILES]
    return [a,'0010011001',reverse(h),'0010011010011010',r,'00100',reverse(b)]


def turns(path, start='N'):
    w = ''
    for a,b in zip(start+path, path):
        turn = (DIR.index(b)-DIR.index(a)) % 4
        assert turn in (1,3)
        w += '0' if turn==1 else '1'
    return w


def replay(parts):
    """First synthesize a seed. Then independently execute the ant with ONLY that seed."""
    w = ''.join(parts)
    labels = ''.join(l*len(p) for l,p in zip('i-h-r-j',parts))
    x=y=q=0
    first={}
    for c in w:
        first.setdefault((x,y),c)
        q=(q+(1 if c=='0' else -1))%4
        u,v=VEC[q]
        x+=u
        y+=v
    seed=sorted(p for p,c in first.items() if c=='1')
    black=set(seed)
    pos=(0,0)
    heading=(0,1)
    live,edges,calls={},[],[]
    for t in range(len(w)):
        bit=pos in black
        assert bit==(w[t]=='1'), (t,pos,labels[t])
        calls.append((pos,bit,labels[t]))
        a,b=heading
        if bit:
            heading=(-b,a)
            black.remove(pos)
            if pos in live:
                k=live.pop(pos)
                edges.append((k,t,pos,labels[k]+labels[t]))
        else:
            heading=(b,-a)
            black.add(pos)
            assert pos not in live
            live[pos]=t
        pos=pos[0]+heading[0],pos[1]+heading[1]
    assert len(seed)+len(live)+2*len(edges)==len(w)
    return seed,calls,sorted(edges)


def arrow_bounds(edges, prescribed=False):
    """Minimum sup threshold eliminating every 4-arrow path, plus actual depths."""
    # DP for each length j stores the largest bottleneck separation for a
    # j-edge path ending here. -1 means no path of that length.
    done=[]
    best=[-1]*5
    for w,r,(x,y),label in edges:
        v=[float("inf")]+[-1]*4
        for a,b,(u,t),g,U in done:
            if a<w<b<r:
                dist=max(abs(x-u),abs(y-t))
                if prescribed and dist>1:
                    assert RANK[g]<RANK[label]
                for j in range(1,5):
                    v[j]=max(v[j],min(dist,U[j-1]))
        done.append((w,r,(x,y),label,v))
        best=[max(c,p) for c,p in zip(best,v)]
    return [max(b,0) for b in best[1:]]


def caps(edges):
    """Maximum simultaneously live across all cuts on any column, then any row."""
    changes=sorted((t,inc,p) for w,r,p,_ in edges for t,inc in ((w,1),(r,-1)))
    def peak(axis):
        counts=Counter()
        ans=0
        for _,inc,p in changes:
            counts[p[axis]]+=inc
            ans=max(ans, counts[p[axis]])
        return ans
    return [peak(0),peak(1)]


def four_check(tiles):
    parts=four(tiles)
    seed,calls,E=replay(parts)
    expect=Counter(((4*k+x,2*k+y),label) for k,bit in enumerate(tiles) if bit
                   for label,points in SITES.items() for x,y in points)
    assert Counter((p,g) for w,r,p,g in E)==expect
    bounds=arrow_bounds(E, True)
    assert bounds[2]<=1
    return parts,seed,calls,E,bounds


def periodic(calls, origin, drift):
    """All visits at each physical site on a two-sided lift.
    Remove whole periods from both the spatial location and the date."""
    dx,dy=drift
    assert dx and dy
    h=abs(dx)
    by=defaultdict(list)
    for t,((x,y),bit,_) in enumerate(calls):
        x-=origin[0]
        y-=origin[1]
        k=(x-x%h)//dx
        by[x%h,y-k*dy].append((t-k*len(calls),bit))
    F,D=set(),set()
    for z,lst in by.items():
        lst.sort()
        assert all(a[1]!=b[1] for a,b in zip(lst,lst[1:]))
        if lst[0][1]: F.add(z)
        if not lst[-1][1]: D.add(z)
    return F,D,set(by)


def shift(S, u, d, t):
    dx,dy=u
    h=dx*d
    return {((x+t*dx)%h, y+t*dy-((x+t*dx)//h)*d*dy) for x,y in S}


def pitch(S,u,d):
    # Stabilizers of the cyclic translation group are subgroups.
    assert S
    return next(t for t in range(1,d+1) if d%t==0 and shift(S,u,d,t)==S)


def mask_test(d,calls,parts,u,n):
    """Verify one full two-sided period, physical registration and period joins."""
    roles={}
    start=0
    for name,w,s in zip('i-h-r-j',parts,[1,0,-1,0,1,0,-1]):
        if s:
            p=len(w)//n
            assert w==w[:p]*n
            strip=calls[start:start+2*p]
            dx,dy=(a*d*s for a in u)
            for ((x,y),b,_),((X,Y),B,_) in zip(strip,strip[p:]):
                assert (X-x,Y-y,B)==(dx,dy,b)
            roles[name]=periodic(strip[:p],(0,0),(dx,dy))
        start+=len(w)
    (Fi,Di,Si),(Fh,Dh,Sh),(Fr,Dr,Sr),(Fj,Dj,Sj)=[roles[l] for l in 'ihrj']
    assert Di & Sh == Fh & Si
    assert Dr & Sj == Fj & Sr
    assert not ((Si|Sh)&Sr) and not (Sh&Sj)
    U,V=Di-Sh,Fj-Sr
    assert U & Sj == V & Si == U & V
    paid=U&V
    assert paid=={(0,0),(1,0)}
    assert Fi and Dj and U-V and V-U
    for M in (paid, U, V, Di&Sh, Dr&Sj):
        assert pitch(M,u,d)==d
    return dict(U=len(U),V=len(V),paid=len(paid),unpaid_i=len(U-V),
                unmatched_j=len(V-U),pitches=[pitch(M,u,d) for M in (U,V,paid)])


# A second family with two buyers. All listed i terminals are paid by h or j.
# r is a disjoint return route. Direction strings denote departures.
BASE=('ESESENENENWNWNEN','WSWSESESWSWNWNWS','WSWSESWSWNWSWSENWNES')
SPECIAL=('ESENESENENWNWNEN','WSWSESESWSWSWNWN','WSWSESWSWSENWNWSWSENWNES')


def triple_lifts(d):
    if d==2:
        return 2, ((0,0),(3,1),(2,4)), ('ENESENENWNWN','ESESWSWNWSWS','ESWSWSENWNESWSWS')
    assert d%4==0 and d>=4
    m=d//4
    return 1, ((0,0),(6,2),(5,5)), tuple((a if m==1 else b)+a*(m-1) for a,b in zip(BASE,SPECIAL))


def triple_parts(d,n):
    c,_,(i,h,j)=triple_lifts(d)
    if d==2:
        paths=[i*n,'ENESESWSWS',h*n,'ENWNWNWNWNWN','ENWNENEN'*n,'ENENESESWSWSES',j*n]
    else:
        mid='WSWNWNENWNWNWN' if d==4 else 'ENESWNWNWSWNWNWNWN'
        paths=[i*n,'ESESW',(h*(n+2))[17:n*len(h)+16],mid,'EN'*(n*d),
               'ENENENESESES',(j*n)[4:n*len(j)-16]]
    out=[]
    prev='N'
    for path in paths:
        out.append(turns(path,prev))
        prev=path[-1]
    return out


def triple_masks(d):
    c,starts,W=triple_lifts(d)
    result=[]
    for (x,y),w,s in zip(starts,W,(1,-1,-1)):
        origin=(x,y)
        calls=[]
        for move,b in zip(w,turns(w,w[-1])):
            assert ((x+y)%2==0)==(move in 'EW')
            calls.append(((x,y),int(b),''))
            dx,dy=VEC[DIR.index(move)]
            x+=dx
            y+=dy
        drift=(s*d,s*d*c)
        assert (x-origin[0],y-origin[1])==drift
        result.append(periodic(calls,(0,0),drift))
    (F,D,S),(G,E,T),(V,J,W)=result
    H=D&T
    U=D-T
    assert H and H==G&S
    assert U and U<=W and not E&W and (S|T)&V==U and U<=V
    assert F and G-S and V-(S|T) and E and J
    assert pitch(U,(1,c),d)==pitch(V,(1,c),d)==d
    return H,U,V,F,S


def triple_check(d,n):
    c=triple_lifts(d)[0]
    parts=triple_parts(d,n)
    seed,calls,E=replay(parts)
    H,U,V,F,S=triple_masks(d)
    # Check actual purchases on every interior cell, using next reads only.
    for j in range(2,n-1):
        for name,mask in [('ih',H),('ij',U)]:
            got=Counter((x-j*d,y-j*d*c) for w,r,(x,y),g in E if g==name and x//d==j)
            assert got==Counter(mask),(d,j,name,got,mask)
    bounds=arrow_bounds(E)
    return parts,seed,calls,E,bounds,dict(ih=len(H),U=len(U),V=len(V),pitches=[d,d])


def summary(parts,seed,calls,E,bounds,masks):
    return dict(seed_size=len(seed),steps=len(calls),holes=len(calls)-2*len(E),
                payments=dict(sorted(Counter(g for w,r,p,g in E).items())),caps=caps(E),
                max_bottleneck_by_path_length=bounds, masks=masks)


def check_source_gate(d):
    """A period-p source must agree on every pair of queried sites related by p*u.
    In a dyadic cell every p not divisible by d generates the half-period shift."""
    _,_,_,F,S=triple_masks(d)
    u=(1,triple_lifts(d)[0])
    delta=shift(F,u,d,d//2)&(S-F)
    assert delta, d
    white=min(delta)
    black=next(iter(shift({white},u,d,d//2)))
    assert black in F and white in S-F
    return dict(black=black,white=white)


def save(kind,d,parts,seed,calls,E,B,m):
    assert B[-1]<=1
    report=summary(parts,seed,calls,E,B,m)
    starts=[sum(map(len,parts[:j])) for j in range(len(parts))]
    return dict(kind=kind,scale=d,report=report,initial_black=seed,
                pass_names='i-h-r-j',starts=starts,
                versions=[[w,r,x,y,g] for w,r,(x,y),g in E])


def audit():
    for b in range(1,8):
        for bits in product((0,1),repeat=b):
            four_check(bits)
    print('All 254 nonempty binary schedules of length at most seven passed.')
    print('kind d steps seed holes payments (column,row peaks) R_min masks')
    results=[]
    for d in (2,4,8,16,32,64):
        n=12
        P=([1]+[0]*(d//2-1))*n
        parts,seed,calls,E,B=four_check(P)
        m=mask_test(d,calls,parts,(2,1),n)
        results.append(save('four',d,parts,seed,calls,E,B,m))
        parts,seed,calls,E,B,m=triple_check(d,n)
        m['source_test']=check_source_gate(d)
        results.append(save('triple',d,parts,seed,calls,E,B,m))
    # One common physical cut, distinct finite zones.
    tiles=sum((([1]+[0]*(d//2-1))*12 for d in SCALES),[])
    parts,seed,calls,E,B=four_check(tiles)
    results.append(save('zoned',list(SCALES),parts,seed,calls,E,B,{}))
    for r in results:
        a=r['report']
        print(r['kind'],r['scale'],a['steps'],a['seed_size'],a['holes'],
              a['payments'],a['caps'],a['max_bottleneck_by_path_length'][-1],a['masks'])
    for d in (128,256,512,1024,2048):
        check_source_gate(d)
    print('Half-shift disagreements verified on the triple lifts at all dyadic scales 2 through 2048.')
    file=Path(__file__).with_name('witnesses.json')
    file.write_text(json.dumps([r for r in results if r['kind']=='zoned' or r['scale'] in SCALES],
                               separators=(',',':'))+'\n')


if __name__=='__main__':
    audit()
