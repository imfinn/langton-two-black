# Python 3.10+, standard library only. Run without -O.
# Adapted from the supplied five-row proof packet, modules
# symbolic_east.py, words.py, and certify.py.
from types import SimpleNamespace

def edge_tools():
    """All-parameter EAST interface certificate for the five-row triangular ant family."""
    from dataclasses import dataclass
    U='49475797772702';V='33113836661631';A='494757977727494797772702';B='331138366616313338361631'
    P='4945202977';Q='3363836663';R='27494797772702';H='13338361631';G='13311383666163'
    def move(mask,d):
     y=int(d)%5;h=1 if int(d)<5 else -1;b=mask>>y&1;z=y+h*(2*b-1);mask^=1<<y
     if not 0<=z<5:return mask,z,0
     c=mask>>z&1;mask^=1<<z;h=h if b!=c else -h;return mask,z,h
    def stream(mask,w,mode="edge"):
        L=[];Rt=[];last=None
        for ix,d in enumerate(w):
            h=1 if int(d)<5 else -1
            if mode=='edge':(L if h==1 else Rt).append(d)
            else:L.append('1' if h==1 else '2')
            mask,y,j=move(mask,d)
            if mode=='edge' and j!=0:(L if j==-1 else Rt).append(str(y+(5 if j==-1 else 0)))
            if mode!='edge':Rt.append('1' if j==-1 else '2' if j==1 else '0')
            if j==0:assert ix==len(w)-1
            last=(y,j)
        return mask,''.join(L),''.join(Rt),last
    @dataclass(frozen=True)
    class Aff:
     c:int=0;a:int=0;b:int=0
     def __add__(self,o):
      if isinstance(o,int):o=Aff(o)
      return Aff(self.c+o.c,self.a+o.a,self.b+o.b)
     def __sub__(self,o):return self+-o
     def __neg__(self):return Aff(-self.c,-self.a,-self.b)
     def __mul__(self,d):return Aff(self.c*d,self.a*d,self.b*d)
     def eval(self,a,b):return self.c+self.a*a+self.b*b
    def part(w,n=1):return w,Aff(n) if isinstance(n,int) else n
    def center(n,j):
     v=[[(G,n),('133113836661',1)],[(P,n),('49452029',1)],[(Q,n),('336383',1)],[(R,1),(U,n-1),('4947579',1)],[(H,1),(V,n-1),('3311383',1)]]
     return [30,10,30,11,30][j],[part(w,e) for w,e in v[j]]
    def pair(k,r,j,top,last):
     pp=[part((U,V)[j],r),part((A,B)[j]),part((U,V)[j],k-r-1)]
     if top:pp.append(part((('494757','33113') if last else ('4947579','3311383'))[j]))
     return [14,24][j],pp
    def delimiter(k,t,top,bottom):
     if bottom and t>=2:return ([8,24,13,26][t-2],[part(['249475797772702',V,'49472702','331'][t-2])])
     if t==0:return 10,[part(P,k),part('494524' if top else '49452')]
     if t==1:return 30,[part(Q,k),part('336')]
     if t==2:return 11,[part(R),part(U,k-1)]
     return 30,[part(H),part(V,k-1)]
    def reduce_word(seq):
     out=[]
     for w,e in seq:
      if not w or e==Aff():continue
      for j in range(1,len(w)+1):
       if len(w)%j==0 and w==w[:j]*(len(w)//j):
        e=e*(len(w)//j);w=w[:j];break
      if out and out[-1][0]==w:out[-1]=(w,out[-1][1]+e)
      else:out.append((w,e))
     return out
    def shape(col,mode="edge"):
     mask,items=col;left=[];right=[];last=None
     for w,e in items:
        if e==Aff():continue
        assert min(e.a,e.b,e.c)>=0 and (last is None or last[1]!=0)
        m,L,R,d=stream(mask,w,mode)
        if e.a==e.b==0:
            for t in range(e.c):
              assert last is None or last[1]!=0
              mask,L,R,last=stream(mask,w,mode);left.append(part(L));right.append(part(R))
            continue
        if m==mask:
            assert d[1]!=0;left.append((L,e));right.append((R,e));last=d
        else:
            assert e.c>=1,('zero-special needed',mask,w,e)
            left.append(part(L));right.append(part(R));mask=m
            m2,L,R,last=stream(mask,w,mode);assert m2==mask and last[1]!=0
            left.append((L,e-1));right.append((R,e-1))
     return reduce_word(left),reduce_word(right),last
    def suite():
     a=Aff(0,1,0);b=Aff(0,0,1);n=a+4;checks=[]
     def add(name,L,R):checks.append((name,L,R))
     for j in range(4):add('central'+str(j),center(n,j),center(n,j+1))
     add('central_to_first',center(n,4),pair(n-1,Aff(),0,True,False))
     for top in (False,True):
      for last in (False,True):
       # top k>=3 is covered even by a specialization-free larger domain k>=1.
       k=a+1 if last else a+b+2;r=a
       add(f'pair.{top}.{last}',pair(k,r,0,top,last),pair(k,r,1,top,last))
      for nextlast in (False,True):
       k=a+2 if nextlast else a+b+3;r=a
       add(f'pair_next.{top}.{nextlast}',pair(k,r,1,top,False),pair(k,r+1,0,top,nextlast))
      for bottom in ((False,) if top else (False,True)):
       k=Aff(1) if bottom else a+2
       add(f'pair_delimiter.{top}.{bottom}',pair(k,k-1,1,top,True),delimiter(k,0,top,bottom))
       for j in range(5 if bottom else 3):
        add(f'delimiter.{top}.{bottom}.{j}',delimiter(k,j,top,bottom),delimiter(k,j+1,top,bottom))
      for nextlast in (False,True):
       k=Aff(2) if nextlast else a+3
       add(f'del_next.{top}.{nextlast}',delimiter(k,3,top,False),pair(k-1,Aff(),0,False,nextlast))
     return checks
    def polynomial_equal(lhs,rhs):
        # Word fingerprint with formal, independent indeterminates X,J,K.
        # A linear prefix c+a*u+b*v contributes X^c J^a K^b.
        from collections import Counter
        lengths=sorted({len(w) for seq in (lhs,rhs) for w,e in seq})
        common={};coeff=Counter();size=[Aff(),Aff()]
        for h in lengths:
            q=Counter({0:1})
            for l in lengths:
                if l==h:continue
                old=q.copy()
                for j,c in old.items():q[j+l]-=c
            common[h]=[(i,c) for i,c in q.items() if c]
        for side,seq in enumerate((lhs,rhs)):
            k=Aff();sgn=1 if side==0 else -1
            for w,e in seq:
                end=k+e*len(w)
                for i,d in enumerate(w):
                    for j,c in common[len(w)]:
                        coeff[(k.c+i+j,k.a,k.b)]+=sgn*c*(1+int(d))
                        coeff[(end.c+i+j,end.a,end.b)]-=sgn*c*(1+int(d))
                k=end
            size[side]=k
        rem={t:v for t,v in coeff.items() if v}
        return size[0]==size[1] and not rem,len(coeff),sum(len(w) for w,e in lhs+rhs)

    return SimpleNamespace(Aff=Aff, move=move, part=part,
                           center=center, pair=pair,
                           delimiter=delimiter, shape=shape,
                           suite=suite,
                           polynomial_equal=polynomial_equal)

e = edge_tools()

"""Proposed five-row ascending-block local transaction words.
Digits 0..4 mean arrival eastward at that height, and 5..9 westward.
Each entry is (literal, repetition count).
"""
WA="77727024947579"; WB="66616313311383"; X="5297702494"; Y="6638363336"
cap=("779","66616383","777270249475797","666163133113836661","520297749452029","663836333666383")
cap_masks=(22,9,7,17,18,8)
def wcap(j):return cap_masks[j],[(cap[j],1)]
def wp(c,i,r,end):
    if c==0:return 7,[(WA,i),('7772749479',1),(WA,r),('7' if end else '',1)]
    if end:return 17,[(WB,i),('66616313338361',1)]
    return 17,[(WB,i),('666163133383616313311383',1),(WB,r-1)]
def delim(c,k):
    if c==0:return 22,[(X,k),('529',1)]
    return 8,[(Y,k),('66383',1)]
def west_mid(c,n):
    if c==0:return 11,[('6',1),(Y,n),('66383',1)]
    return 13,[('7024947579',1),(WA,n),('7',1)]
EU='49475797772702';EV='33113836661631';EA='494757977727494797772702';EB='331138366616313338361631'
EP='4945202977';EQ='3363836663';ER='27494797772702';EH='13338361631'
def east_mid(c,n):
    return [(30,[('13311383666163',n),('133113836661',1)]),(10,[(EP,n),('49452029',1)]),(30,[(EQ,n),('336383',1)]),(11,[(ER,1),(EU,n-1),('4947579',1)]),(30,[(EH,1),(EV,n-1),('3311383',1)])][c]
def ep(c,i,r,first,end):
    A,B,core,short,suffix,m=[(EU,EA,EU,'494757','4947579',14),(EV,EB,EV,'33113','3311383',24)][c]
    return m,[(A,i),(B,1),(core,r),((short if end else suffix) if first else '',1)]
def ed(c,k,first,last):
    rows=[(10,[(EP,k),('49452',1),('4' if first else '',1)]),(30,[(EQ,k),('336',1)]),(11,[(ER,1),(EU,k-1)]),(30,[(EH,1),(EV,k-1)])]
    if last:
        rows[2:]=[(8,[('249475797772702',1)]),(24,[('33113836661631',1)]),(13,[('49472702',1)]),(26,[('331',1)])]
    return rows[c]
def family(n):
    assert n>=3
    cols=[wcap(i) for i in range(6)]
    for k in range(2,n+1):
        for i in range(k):cols.extend(wp(c,i,k-1-i,i==k-1) for c in range(2))
        cols.append(delim(0,k))
        if k<n:cols.append(delim(1,k))
    cols.extend(west_mid(c,n) for c in range(2));m=len(cols)
    cols.extend(east_mid(c,n) for c in range(5))
    for k in range(n-1,0,-1):
        for i in range(k):cols.extend(ep(c,i,k-1-i,k==n-1,i==k-1) for c in range(2))
        cols.extend(ed(c,k,k==n-1,k==1) for c in range(6 if k==1 else 4))
    return cols,m

A=e.Aff;V=A(0,1,0);W=A(0,0,1);Z=A()
def col(data):
    m,parts=data
    return m,[e.part(w,k) for w,k in parts if w]
def verify_order(col,first,last):
    """Check chronology in each physical column for arbitrary repetition counts.
    Enumerate possible masks and entry-side states through finite powers of each literal.
    """
    mask,parts=col
    states={(mask,-first)} # previous exit opposite incoming direction
    for word,num in parts:
        following=set()
        if not word:continue
        def advance(st):
            mask,exit=st
            for s in word:
                h=1 if int(s)<5 else -1;assert h==-exit,(col,word,s,h,exit)
                mask,y,exit=e.move(mask,s)
            return mask,exit
        for start in states:
            st=start
            for i in range(num.c):st=advance(st)
            following.add(st)
            if num.a or num.b:
                seen={st}
                while True:
                    st=advance(st);following.add(st)
                    if st in seen:break
                    seen.add(st)
        states=following
    assert all(d==last for _,d in states),(first,last,col,states)
def main():
    proofs=[]
    def check(name,left,right,synthetic=False):
        ll,lr,_=e.shape(left);rl,rr,_=e.shape(right)
        if synthetic:lr=[e.part('1')]+lr
        ok,m,_=e.polynomial_equal(lr,rl);assert ok,(name,lr,rl)
        proofs.append((name,m))
    def wc(i):return col(wcap(i))
    def wpcol(i,r,j,end):return col(wp(j,i,r,end))
    def wd(i,k):return col(delim(i,k))
    def wm(i,n):return col(west_mid(i,n))
    for i in range(5):check('west endcap '+str(i),wc(i),wc(i+1))
    check('endcap to first pair',wc(5),wpcol(Z,A(1),0,False))
    for end in [False,True]:
        b=Z if end else W+1
        for j in [0,1]:verify_order(wpcol(V,b,j,end),-1,1)
        check('west within pair '+str(end),wpcol(V,b,0,end),wpcol(V,b,1,end))
        check('west next pair '+str(end),wpcol(V,b+1,1,False),wpcol(V+1,b,0,end))
    k=V+2;n=V+4
    check('west to delimiter',wpcol(k-1,Z,1,True),wd(0,k))
    check('west delimiter',wd(0,k),wd(1,k))
    check('west new group',wd(1,k),wpcol(Z,k,0,False))
    check('west to center',wd(0,n),wm(0,n))
    check('west center',wm(0,n),wm(1,n))
    check('synthetic central crossing',wm(1,n),e.center(n,0),True)
    for c in [*(wc(i) for i in range(6)),wd(0,k),wd(1,k),wm(0,n),wm(1,n)]:verify_order(c,-1,1)
    assert not e.shape(wc(0))[0]
    for name,L,R in e.suite():check('east '+name,L,R)
    for j in range(5):verify_order(e.center(n,j),1,1)
    for top in [False,True]:
        for end in [False,True]:
            b=Z if end else W+1
            for j in (0,1):verify_order(e.pair(V+b+1,V,j,top,end),1,1 if top else -1)
        for bottom in ([False] if top else [True,False]):
            k=A(1) if bottom else V+2
            for j in range(6 if bottom else 4):
                verify_order(e.delimiter(k,j,top,bottom),1,0 if top and j==0 else -1)
    far=e.delimiter(A(1),5,False,True);assert not e.shape(far)[1]
    assert len(proofs) == 47
    return proofs

def formula(n):
    return (112*n**3+240*n*n+536*n+381)//3

def initial_masks(n):
    W=[13,11,22]
    for k in range(n,1,-1):
        W += [17,7]*k + ([8,22] if k>2 else [8,18])
    W += [17,7,9,22]
    E=[30,10,30,11,30]
    for k in range(n-1,0,-1):
        E += [14,24]*k
        E += [10,30,11,30] if k>1 else [10,30,8,24,13,26]
    return W[::-1]+E,len(W)

def literal(n):
    row,m=initial_masks(n)
    black={(x,y) for x,w in enumerate(row) for y in range(5)
           if (w>>y)&1}
    x,y,h,t=m,1,1,0
    ds=[(0,1),(1,0),(0,-1),(-1,0)]
    while 0<=x<len(row) and 0<=y<5:
        b=(x,y) in black
        black.symmetric_difference_update({(x,y)})
        h=(h+(1 if not b else -1))%4
        dx,dy=ds[h];x+=dx;y+=dy;t+=1
        assert t<=formula(n)
    assert (x,y,h)==(m+2*n+3,5,0)
    return t

if __name__ == "__main__":
    proofs=main()
    for n in (2,3):
        assert literal(n)==formula(n)
    for n in (4,5,6,7):
        cols,m=family(n)
        masks,s=initial_masks(n)
        assert ([x for x,_ in cols],m)==(masks,s)
        assert len(cols)==2*(n*n+3*n+3)
        visits=sum(len(w)*k for _,runs in cols for w,k in runs)
        assert 2*visits-1==formula(n)
    print("PASS: 47 all-parameter interfaces, local order,")
    print("two small boards, and four cubic coefficients.")
