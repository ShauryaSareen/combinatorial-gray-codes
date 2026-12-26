"""Balanced cycles by star transpositions. Python >=3.10. Run without -O."""
from itertools import permutations
from math import factorial
from collections import Counter,defaultdict
import sys

cert={
5:('141323132434123424123231242434',1),
6:('353232341242124125425131454541352342431312521451312145215213424324542145314345323141434543213435134351213131235343453432414145234152534145141342',3)}
table={
(0,1,3,2):('12121312123212123212123','121212','12131213'),
(1,0,2,3):('21213212123121213212123','212121','21232123'),
(1,2,3,0):('12121313121213123121312','121212','13121312')}
def sw(x,i,j=0):
    v=list(x);v[j],v[i]=v[i],v[j]
    return tuple(v)
def odd(x):
    return sum(b<a for i,a in enumerate(x) for b in x[i+1:])%2
def walk(x,s,c=0):
    yield x
    for i in s:
        x=sw(x,i,c);yield x
def lace(u,v,c,active,requests):
    assert odd(u)!=odd(v)
    if len(active)==4:
        for p in permutations([i for i in active if i!=c]):
            b=(c,)+p
            rel=tuple(b.index(u.index(v[i])) for i in b)
            if rel not in table:continue
            path,hexa,octa=table[rel]
            L=next(requests,0)
            if rel==(1,0,2,3) and L==6:path='21231212132121231212132'
            P=list(walk(u,[b[int(i)] for i in path],c))
            assert P[-1]==v and len(set(P))==len(P)==24
            if L:
                G=list(walk(u,[b[int(i)] for i in (hexa if L==6 else octa)],c))
                assert G[0]==G[-1] and len(set(G))==L
                for q in range(0,L,2):assert P.index(G[q])^1==P.index(G[q+1])
                return P,[G[:-1]]
            return P,[]
        raise AssertionError()
    h=next(i for i in active if i!=c and u[i]!=v[i])
    alphabet=sorted(u[i] for i in active)
    order=[u[h]]+[x for x in alphabet if x not in (u[h],v[h])]+[v[h]]
    return assemble(u,c,h,active,order,requests,v)
def assemble(u,c,h,active,order,requests,v=None):
    P=[];G=[];small=tuple(i for i in active if i!=h)
    def bridge(a,b):
        z=list(u);z[h]=a;z[c]=b
        remaining=[i for i in active if i not in (c,h)]
        for i,t in zip(remaining,sorted(set(u[j] for j in active)-{a,b})):z[i]=t
        return tuple(z) if odd(z)!=odd(u) else sw(z,*remaining[:2])
    entry=u if v is not None else sw(bridge(order[-1],order[0]),h,c)
    for j,a in enumerate(order):
        end=bridge(a,order[j+1]) if j+1<len(order) else (v or bridge(a,order[0]))
        p,g=lace(entry,end,c,small,requests)
        P+=p;G+=g
        entry=sw(end,h,c)
    if v is None:assert entry==P[0]
    return P,G
def construct(n,t=None):
    k=n-2;m=n-1;M=n-1;N=n
    if t is None:t=tuple(3-i if n%2 and i in (1,2) else i for i in range(1,k+1))
    assert sorted(t)==list(range(1,k+1)) and odd(t)==n%2
    def twist(u):
        return tuple(t[i-1] if i<=k else i for i in u)
    def inv(u):return tuple(t.index(i)+1 for i in u)
    r=X0=tuple(range(1,k+1))
    for _ in range(m):r=twist(r)
    assert r==X0
    def g(t):return twist(t[-1:]+t[:-1])
    def A(t):return (M,)+t
    def B(t):return g(A(t))
    def D(j,t):return sw(A(t),j)
    X=tuple(range(k));c=k-1
    a=sw(tuple(range(1,k+1)),0,2)
    sizes=([8] if k%2 else [])+[6]*((k-2)//2-(k%2))
    U,polygons=lace(a,sw(a,1,c),c,X[1:],iter(sizes))
    assert len(polygons)==len(sizes)
    V,_=assemble(a,c,0,X,[i for i in range(1,k+1) if i!=3],iter(()))
    if polygons[0][0][1]==t[2]:
        b=next(i for i in X0 if i not in (3,t[2]))
        def rename(u):return tuple(b if a==t[2] else t[2] if a==b else a for a in u)
        U=list(map(rename,U))
        polygons=[list(map(rename,H)) for H in polygons]
    chosen=[]
    extra={}
    for H in polygons:
        chosen.extend(zip(H[:-2:2],H[1:-2:2]))
        u,v=H[-2:]
        extra[u,v]=[u]+H[-3::-1]+[v]
        extra[v,u]=list(reversed(extra[u,v]))
    assert len(chosen)==k-2
    w,y=chosen[0]
    x=inv(w[1:]+w[:1])
    assert x in V and B(x)==D(1,w)
    z=sw(g(B(x)),2)[1:]
    graph=defaultdict(list)
    def path(*p):
        for a,b in zip(p,p[1:]):
            graph[a].append(b);graph[b].append(a)
    def H(t):return (N,)+t
    moved={frozenset(e) for e in chosen}
    for T in (U,V):
        for j,u in enumerate(T):
            v=T[(j+1)%len(T)]
            path(A(u),H(u))
            if u!=x:path(H(u),B(u))
            if j%2:path(B(u),B(v))
            elif frozenset((u,v)) not in moved:
                path(A(u),*(D(k,t) for t in extra.get((u,v),[u,v])),A(v))
    path(A(w),B(x))
    for j,(u,v) in enumerate(chosen,2):
        p,_=lace(z if j==2 else u,v,j-1,X,iter(()))
        path(H(x) if j==2 else A(u),*(D(j,t) for t in p),A(v))
    assert len(graph)==factorial(n)//m and all(len(a)==2 for a in graph.values())
    cur=A(x);prev=None;seen=set();shift=0;word=[]
    while cur not in seen:
        seen.add(cur)
        nxt=next(v for v in graph[cur] if v!=prev)
        if nxt[0]==N:
            seen.add(nxt);a,b=graph[nxt]
            other=a if b==cur else b
            j=(other.index(M)-cur.index(M))%m
            word.extend([1+shift,1+(shift-j)%m]);shift=(shift-j)%m
            prev,cur=nxt,other
        else:
            i=cur.index(nxt[0]);assert sw(cur,i)==nxt
            word.append(1+(shift+i)%m);prev,cur=cur,nxt
    assert cur==A(x) and len(seen)==len(graph) and shift in (1,m-1)
    return (M,N)+x,word,shift
def verify(n):
    if n in cert:
        seed=tuple(range(n));p,s=cert[n];word=list(map(int,p))
    else:
        seed,word,s=construct(n)
    m=n-1
    moves=[1+(i-1+j*s)%m for j in range(m) for i in word]
    assert Counter(moves)=={i:n*factorial(n-2) for i in range(1,n)}
    seen=set()
    for t in walk(seed,moves):seen.add(t)
    assert t==seed and len(seen)==len(moves)==factorial(n)
    print('n',n,'vertices',len(seen),'shift',s,'per generator',n*factorial(n-2))
def check4():
    start=tuple(range(4));counts=Counter()
    def visit(v,seen,moves):
        for i in (1,2,3):
            z=sw(v,i)
            if z not in seen:visit(z,seen|{z},moves+[i])
            elif z==start and len(seen)==24:
                counts[tuple(sorted(Counter(moves+[i]).values()))]+=1
    visit(start,{start},[])
    assert (8,8,8) not in counts
    print('n=4 rooted oriented cycle counts',counts)
if __name__=='__main__':
    check4()
    for n in range(5,int(sys.argv[1] if len(sys.argv)>1 else 9)+1):verify(n)
