"""Binary necklace constructor from Audit 04.1. Use build(n) for odd n >= 3."""
import sys,random,json
from collections import defaultdict,deque
from array import array

def order(n):
    # First occurrences by descending reflected Gray index, with zero moved first.
    where=array('i',[-1])*(1<<n)
    words=[0]
    where[0]=0
    for i in range((1<<n)-1,0,-1):
        w=i^(i>>1)
        if where[w]>=0:continue
        a=len(words)
        words.append(w)
        for j in range(n):
            where[w]=a
            w=(w>>1)|((w&1)<<(n-1))
    return words,where

def build(n):
    W,I=order(n)
    M=len(W)
    path=[[j-1,j+1] for j in range(M)]
    path[0]=[1]
    path[-1]=[M-2]
    zone=set()
    for d in range(n//3,2,-1):
        if n%d:continue
        k=n//d
        roots,_=order(d)
        for j,A in enumerate(roots):
            if A.bit_count()%2==0 or any(d%h==0 and A>>h==A% (1<<(d-h)) for h in range(1,d)):continue
            B=A^1
            def index(blocks):
                x=0
                for b in blocks:x=(x<<d)|b
                assert W[I[x]]==x
                return I[x]
            F=[A,A|2] if j==1 else [roots[j-1],A]
            base=F+[A]*(k-2)
            other=base.copy()
            other[-2]^=1
            pairs=[(index(base),index(other))]
            for h in range(1,k-3):
                p=F+[A]*(k-4-h)+[B]*(h+1)
                a,b=index(p+[A]),index(p+[B])
                pairs.append((a,b) if h%2 else (b,a))
            pairs.extend([(index([A]+[B]*(k-2)+[A]),index([A]+[B]*(k-1))),(index([B]*k),index([A]*k))])
            for group in (pairs[:-2],pairs[-2:]):
                ids=sum([list(p) for p in group],[])
                zone.update(range(min(ids),max(ids)+1))
            for a,b in pairs:
                path[a].remove(b)
                path[b].remove(a)
            for (_,a),(b,_) in zip(pairs,pairs[1:]+pairs[:1]):
                path[a].append(b)
                path[b].append(a)
    prev,x=-1,0
    order_path=[]
    while True:
        order_path.append(x)
        nxt=[y for y in path[x] if y!=prev]
        if not nxt:break
        y,=nxt
        assert (W[x]^W[y]).bit_count()==1 or any(I[W[x]^(1<<b)]==y for b in range(n))
        prev,x=x,y
        assert len(order_path)<=M
    assert x==M-1 and len(order_path)==len(set(order_path))==M
    return W,I,order_path,zone

