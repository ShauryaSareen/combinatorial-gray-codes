"""Direct one-cycle construction: no supported polygons, no U/V split, no relabelling.
Uses only plain Hamilton laceability of star graphs."""
from star import lace, odd, sw, permutations, factorial
import sys
sys.setrecursionlimit(100000)
def build(k,t):               # t tuple: letter i -> t[i-1], letters 1..k ; M=k+1
    m=k+1;M=m;idx=tuple(range(k))
    tw=lambda u:tuple(t[a-1] if a<=k else a for a in u)
    g=lambda v:tw(v[-1:]+v[:-1])
    A=lambda u:(M,)+u
    D=lambda j,u:sw(A(u),j)
    B=lambda u:g(A(u)); C=lambda u:D(k,u)
    adj=lambda a,b:sum(p!=q for p,q in zip(a,b))==2 and a[0]!=b[0]
    ham=lambda j,u,v:lace(u,v,j-1,idx,iter(()))[0]
    for h in permutations(range(1,5)):      # x with three disagreements with w
        x=h+tuple(range(5,k+1)); w=tw(x[-1:]+x[:-1])
        if all(w[i]!=x[i] for i in (1,2,3)):break
    else:raise AssertionError
    z=sw(g(g(A(x))),2)[1:]; assert D(1,w)==B(x) and D(2,z)==g(g(A(x)))
    cyc=ham(k,x,sw(x,0,k-1)); N=len(cyc); i=cyc.index(w)
    if i-1<N-1-i: cyc=[cyc[0]]+cyc[:0:-1]; i=N-i
    q=N-1-i; assert i%2 and q>=2
    if q==2: xp,e=cyc[N-1],cyc[i+1]; F=cyc[i-1:i-5:-1]; S=cyc[i-5:0:-1]
    else: xp,e=cyc[1],cyc[i-1]; F=cyc[i+1:]; S=cyc[2:i-1]
    def T(l):
        if len(l)==4:
            a,b,c,d=l; return [A(a),('H',a),B(a),B(b),('H',b),A(b),C(b),C(c),C(d),A(d),('H',d),B(d),B(c),('H',c),A(c)]
        a,b,c=l[:3]; return [A(a),('H',a),B(a),B(b),('H',b),A(b),C(b),C(c)]+T(l[2:])
    def inner(l):
        a,b,c=l[:3]; return [A(b),('H',b),B(b),B(a),('H',a),A(a),C(a),C(b),C(c)]+T(l[2:])
    out=[B(x),A(w),('H',w),B(w),B(e),('H',e),A(e),C(e),C(w),C(F[0])]+T(F); last=F[-2]
    for j in range(3,k):
        G=S[:6] if j<k-1 else S; S=S[len(G):]; assert len(G)>=6
        out+=[D(j,u) for u in ham(j,last,G[1])]+inner(G); last=G[-2]
    out+=[D(2,u) for u in ham(2,last,z)]+[('H',x),A(x),C(x),C(xp),A(xp),('H',xp),B(xp)]
    # verify
    assert len(out)==len(set(out))==factorial(m)+factorial(k)
    tot=0
    for a,b,c in zip([out[-1]]+out[:-1],out,out[1:]+out[:1]):
        if b[0]=='H':
            tot-=(c.index(M)-a.index(M)); r=[A(b[1])]
            for _ in range(m-1):r.append(g(r[-1]))
            assert g(r[-1])==r[0] and a in r and c in r
        elif c[0]!='H': assert adj(b,c)
    return tot%m,q
def order(t,m):
    r=t
    for _ in range(m-1):r=tuple(t[a-1] for a in r)
    return r==tuple(range(1,len(t)+1))
if __name__=='__main__':
  for k in map(int,sys.argv[1:]):
    c=0;qs=set()
    for t in permutations(range(1,k+1)):
        if odd(t)!=(k%2==1) or not order(t,k+1):continue
        s,q=build(k,t);assert s==1;c+=1;qs.add(q)
        if k>=7 and c>=3:break
    print('n',k+2,'twists',c,'all total +1; q values',sorted(qs)[:8])
