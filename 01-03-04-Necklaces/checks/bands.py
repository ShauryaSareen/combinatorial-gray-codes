"""Verify witnesses, compare every rank count, and reconstruct the third band.
Uses integer rotations independent of Lean's stream representation."""
import json, re, sys
from pathlib import Path
from collections import Counter
from binary_base import build
from pivots import pivot_cycle
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'proof'
def rotate(x,n,k):
    return (x>>k)|((x&((1<<k)-1))<<(n-k))
def canon(x,n):
    return min(rotate(x,n,k) for k in range(n))
def spaced(x,n):
    k=x.bit_count()
    return k>0 and n%k==0 and rotate(x,n,n//k)==x
def fine(a,b,n):
    return (any((a^rotate(b,n,j)).bit_count()==1 for j in range(n))
      and (not spaced(a,n) or a.bit_count()<b.bit_count())
      and (not spaced(b,n) or b.bit_count()<a.bit_count()))
def check(n,r,l):
    assert len(l)>=3
    target={canon(x,n) for x in range(1<<n) if r<=x.bit_count()<=n-r}
    assert len(target)==len(l) and set(l)==target
    assert all(fine(a,b,n) for a,b in zip(l,l[1:]+l[:1]))
    print(n,r,len(l),'classes, fine cycle verified',flush=True)
check(5,1,[1,3,7,15,11,5])
check(5,2,[3,7,5,11])
for n in range(7,16,2):
    s=(src/f'Fine{n}Data.lean').read_text()
    l=sum([json.loads(x) for x in re.findall(r'^def s\d+ : List Nat := (\[.*\])',s,re.M)],[])
    check(n,3,l)
def widest(n,base):
    W,I,L,Z=base
    for r in [1,2]:
        l=pivot_cycle(n,r,base)
        assert len(set(l))==len(l)
        assert set(l)=={x for x in W if r<=x.bit_count()<=n-r}
        assert all(fine(a,b,n) for a,b in zip(l,l[1:]+l[:1]))
        print(n,r,len(l),'classes, pivot cycle verified',flush=True)
for n in range(7,17,2):widest(n,build(n))
def board(n,data):
    base=build(n);widest(n,base);W,I,L,_=base
    assert set(L)==set(range(len(W)))
    ranks=[W[i].bit_count() for i in L]
    ct=Counter(ranks); c=1; slices=[]
    for r in range(1,(n+1)//2):
        if r>1:c=2*ct[r-1]-c
        assert c==sum((a<r or a>n-r) and r<=b<=n-r for a,b in zip(ranks,ranks[1:]))
        slices.append(c)
    print('Path intervals',n,slices,flush=True)
    def word(a):
        assert sum(a)==n and min(a)>0
        return I[int(''.join(str(i%2)*v for i,v in enumerate(a)),2)]
    def edge(a,b):return tuple(sorted([a,b]))
    def convert(xs):return [tuple(map(word,x)) for x in xs]
    cuts,adds,switches=map(convert,data)
    V={i for i,x in enumerate(W) if 3<=x.bit_count()<=n-3}
    E=Counter(edge(a,b) for a,b in zip(L,L[1:]) if a in V and b in V)
    print("cuts, additions",len(cuts),len(adds),flush=True);assert len(adds)==len(cuts)+n-2
    assert len(cuts)==(n-2)*(n//2-3)+int(n%3==0)
    descents=[(W[a].bit_count(),W[b].bit_count()) for a,b in cuts if W[a].bit_count()>W[b].bit_count()]
    assert descents==([(n-5,n-6)] if n%3==0 else [])
    print("descending cuts",descents,flush=True)
    for a,b in cuts:
        assert E[edge(a,b)]==1
        del E[edge(a,b)]
    reserved=set()
    for a,b,c,d in switches:
        for x,y in [(a,b),(c,d)]:
            assert E[edge(x,y)] and edge(x,y) not in reserved
            reserved.add(edge(x,y))
        assert fine(W[a],W[d],n) and fine(W[c],W[b],n)
    for a,b in adds:
        assert a in V and b in V and fine(W[a],W[b],n)
        E[edge(a,b)]+=1
    parent={i:i for i in V}
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for a,b in E:parent[root(a)]=root(b)
    count=len({root(a) for a in V})
    for a,b,c,d in switches:
        if root(a)!=root(c):
            E[edge(a,b)]-=1;E[edge(c,d)]-=1
            E[edge(a,d)]+=1;E[edge(c,b)]+=1
            parent[root(a)]=root(c)
    adj={i:[] for i in V}
    for (a,b),v in E.items():
        assert v in [0,1]
        if v:adj[a].append(b);adj[b].append(a)
    assert all(len(x)==2 for x in adj.values())
    start=min(V);l=[start];u,v=start,adj[start][0]
    while v!=start:
        l.append(v);assert len(l)<=len(V)
        u,v=v,next(x for x in adj[v] if x!=u)
    assert len(set(l))==len(l)==len(V)
    assert all(fine(W[a],W[b],n) for a,b in zip(l,l[1:]+l[:1]))
    print(n,'third band',len(l),'vertices,',count,'components merged. All checks passed.',flush=True)
data=json.loads('['+(here/'board.txt').read_text().strip().replace(']\n[','],[')+']')
assert len(data)==3
for n,d in zip([17,19,21],data):board(n,d)
