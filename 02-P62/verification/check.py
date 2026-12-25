"""Read the printed certificates, reconstruct tours using undirected edge sets."""
from collections import Counter
from itertools import pairwise
from math import factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Use Python without -O")
source = (Path(__file__).resolve().parents[1]/'certificates.tex').read_text()
seeds = re.findall(r'\\begin\{verbatim\}(.*?)\\end\{verbatim\}', source, re.S)
small = {n: list(map(int, ''.join(seed.split())))*repeat
         for n,seed,repeat in zip((5,6,7),seeds,(5,3,7),strict=True)}
table = {}
for line in source.splitlines():
    if not re.match(r'^\d*&\d+&',line):
        continue
    block, deficit, *columns = line.split('&')
    if block:
        k=int(block)
    t=int(deficit)
    assert len(columns)==2 and (k,t) not in table
    delta=Counter()
    paths=[]
    for column in columns:
        ops=[tuple(map(int,g)) for g in re.findall(r'\((\d+),(\d+),(\d+)\)',column)]
        occupied=set()
        for r,x,y in ops:
            assert 1<=r<=k-2 and 1<=x<=k and 1<=y<=k
            assert not occupied.intersection(range(r,r+3))
            occupied.update(range(r,r+3))
            assert x not in (r,r+1) and y not in (r+1,r+2)
            assert x!=y and (x>y)==((k-r)%2==1)
            delta.update([r+(x<r),r+1+(y<r+1)])
            delta.subtract([x,y])
        paths.append(ops)
    for i in range(1,k+1):
        assert delta[i]==(1 if (k-i)%2 else -1)+(i==k)+(i==1 and k%2==1)-(i==t)
    if t==2 and k%2==0:
        assert sum(r==3 and y==2 for ops in paths for r,x,y in ops)==1
    table[k,t]=paths
assert set(table)=={(k,t) for k in range(7,15) for t in range(1,k+1)}
print("Local certificate identities and admissibility:",len(table))

def apply(p,i):
    assert 1<=i<len(p)
    return p[:i-1]+p[i-1:i+1][::-1]+p[i+1:]

def classify_four():
    dist=Counter()
    start=(0,1,2,3)
    def walk(p,seen,uses):
        for i in (1,2,3):
            q=apply(p,i)
            count=tuple(u+(i==a) for a,u in enumerate(uses,1))
            if len(seen)==24:
                if q==start:
                    dist[count]+=1
            elif q not in seen:
                walk(q,seen | {q},count)
    walk(start,{start},(0,0,0))
    assert dist and not dist[(8,8,8)]
    print("Order 4, oriented Hamilton cycles based at identity:",sorted(dist.items()))

    return dist

def match_four():
    # Each undirected Hamilton cycle omits a perfect matching of this cubic graph.
    from itertools import permutations
    vertices=set(permutations(range(1,5)))
    matchings=Counter()
    cycles=Counter()
    def remove(unused,partner):
        if unused:
            u=min(unused)
            for i in (1,2,3):
                v=apply(u,i)
                if v in unused:
                    remove(unused-{u,v},{**partner,u:i,v:i})
            return
        counts=tuple(12-sum(t==i for t in partner.values())//2 for i in (1,2,3))
        matchings[counts]+=1
        stack=[min(vertices)]
        seen=set()
        while stack:
            u=stack.pop()
            if u not in seen:
                seen.add(u)
                stack.extend(apply(u,i) for i in (1,2,3) if i!=partner[u])
        if len(seen)==24:
            cycles[counts]+=1
    remove(vertices,{})
    print('Order 4, perfect matchings, connected complements, balanced complements:',
          sum(matchings.values()),sum(cycles.values()),matchings[(8,8,8)])
    return cycles


def schedule(n,j,side):
    h=0
    while h<n-1:
        left=n-1-h
        k=left if left<=14 else (7 if left%2 else 8)
        t=(j-h if j>h else 2) if left==k else k
        for r,x,y in table[k,t][side]:
            z=j if left==k and j<=h and r==3 and y==2 else h+y
            yield h+r,h+x,z
        h+=k

def word(n,x,r):
    a=list(range(1,n-1))
    a.insert(r-1,n-1)
    a.insert(x-1,n)
    return tuple(a)

def path(n,j,side):
    # Edge test uses actual words. The line graph must have the given two ends.
    g={(x,r):set() for x in range(1,n+1) for r in range(1,n)}
    def change(a,b,delete=False):
        for u,v in [(a,b),(b,a)]:
            if delete:
                g[u].remove(v)
            else:
                assert v not in g[u]
                g[u].add(v)
    for r in range(1,n):
        for x in range(1,n):
            change((x,r),(x+1,r))
        if r>1:
            x=1 if (n-r)%2 else n
            change((x,r),(x,r-1))
    for r,x,y in schedule(n,j,side):
        for a,b in [(r,x),(r+1,y)]:
            for i in (0,1):
                change((b,a+i),(b+1,a+i),True)
                change((b+i,a),(b+i,a+1))
    u=(n,n-1)
    end=(n if n%2 else 1,1)
    assert all(len(g[a])==(1 if a in (u,end) else 2) for a in g)
    labels=[]
    visited={u}
    while u!=end:
        v,=g[u]-visited
        a,b=word(n,*u),word(n,*v)
        i=next(z for z,(s,t) in enumerate(zip(a,b),1) if s!=t)
        assert apply(a,i)==b
        labels.append(i)
        visited.add(v)
        u=v
    assert len(visited)==n*(n-1)
    return labels

def sync(m):
    if m==4:
        return list(map(int,"232123232121"))
    out=[]
    for a,i in enumerate(sync(m-1)):
        out.extend(range(1,m) if a%2 else range(m-1,0,-1))
        out.append(i+(a%2==0))
    return out

def tour(n):
    if n<8:
        yield from small[n]
        return
    pool={(j,s):path(n,j,s) for j in range(1,n) for s in range(2)}
    for s in range(2):
        for a,i in enumerate(sync(n-2)):
            j=i if a%2 else i+2-n%2
            yield from pool[j,s][::-1 if a%2 else 1]
            yield j

def test(n):
    start=tuple(range(1,n+1))
    seen=set()
    count=Counter()
    p=start
    for i in tour(n):
        assert p not in seen
        seen.add(p)
        count[i]+=1
        p=apply(p,i)
    assert len(seen)==factorial(n) and p==start
    assert set(count.values())=={n*factorial(n-2)}
    print("Closed tour",n,len(seen),[count[i] for i in range(1,n)])

if __name__=='__main__':
    undirected=match_four()
    assert classify_four()==undirected+undirected
    for n in range(5,10):
        test(n)
    tested=0
    for n in range(8,37):
        for j in range(1,n):
            totals=Counter(path(n,j,0)+path(n,j,1)+[j,j])
            assert all(totals[i]==2*n for i in range(1,n))
            tested+=1
    print("Path pairs checked from 8 to 36, all deficits:",tested)
