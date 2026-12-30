"""Adversarial checks on raw graphs and exact small lifts. No packages required."""
from collections import Counter
from itertools import combinations
from math import gcd

def rotate(x,n,i):
    return (x >> i) | ((x & ((1<<i)-1)) << (n-i))

def labels(n):
    D={}
    for x in range(1<<n):
        if x in D:continue
        for i in range(n):
            D[rotate(x,n,i)]=x
    return D

def near(n,D):
    m=n//2
    checked=0
    for x in set(D.values()):
        if x.bit_count()!=m+1:continue
        checked+=1
        counts=Counter(D[x^(1<<i)] for i in range(n) if x>>i & 1)
        assert len(counts)>=m and max(counts.values())<=2
    print('middle deletion lemma',n,'representatives',checked)

def cuts(n,D):
    m=n//2
    mid=[x for x in D if m<=x.bit_count()<=m+1]
    raw={x:[x^(1<<i) for i in range(n) if m<=(x^(1<<i)).bit_count()<=m+1] for x in mid}
    cnt=0
    for k in range((m-1)//2+1):
        for F in combinations(sorted({D[x] for x in mid}),k):
            cnt+=1
            seen={x for x in mid if D[x] in F}
            assert len(seen)==n*k
            stack=[next(x for x in mid if x not in seen)]
            seen.add(stack[0])
            while stack:
                for y in raw[stack.pop()]:
                    if y not in seen:
                        seen.add(y);stack.append(y)
            assert len(seen)==len(mid),(n,F)
    print('all raw middle fault sets',n,cnt)

def lifts(n,r):
    D=labels(n)
    V=sorted({D[x] for x in D if r<=x.bit_count()<=n-r})
    steps={(a,b):[i for i in range(n) if (a^rotate(b,n,i)).bit_count()==1] for a in V for b in V}
    def walk(P,S):
        if len(P)==len(V):
            t=steps[P[-1],P[0]]
            if t:yield len({(a+b)%n for a in S for b in t})
            return
        for b in V:
            if b in P:continue
            t=steps[P[-1],b]
            if t:yield from walk(P+[b],{(a+c)%n for a in S for c in t})
    H=Counter(walk([V[0]],{0}))
    assert H
    print('rooted oriented tours by number of shifts',n,r,sorted(H.items()))
    if (n,r)==(5,2):assert max(H)<5

def powers():
    for n in range(17,20002,2):
        p=[1<<i for i in range(n.bit_length())]
        if n==p[-1]+1:p[-1]=7
        assert len({min(a,n-a) for a in p})==len(p)
        s=1
        for a in p:
            assert gcd(a,n)==1 and a<=s
            s+=a
        assert s>=n
    print('dyadic directions, all odd n=17..20001')

if __name__=='__main__':
    assert __debug__
    for n in range(5,20,2):
        D=labels(n)
        near(n,D)
        if n<=13:cuts(n,D)
    for n in (5,7):
        for r in range(1,n//2+1):lifts(n,r)
    powers()
