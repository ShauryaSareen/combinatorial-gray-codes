"""Certificate verification for unrestricted shifts and at most two flips.
Rotations act by right shifts on integer codes. Accumulate all offset choices.
"""
from math import gcd
from itertools import combinations

CERTS = {
    (5,1): [1, 7, 11, 3, 15, 5],
    (5,2): [3, 5, 11, 7],
    (7,1): [1, 3, 9, 5, 7, 15, 63, 27, 43, 11, 13, 19, 23, 29, 31, 47, 55, 21],
    (7,2): [3, 5, 9, 15, 27, 43, 11, 13, 7, 19, 21, 23, 31, 47, 55, 29],
    (7,3): [7, 15, 23, 27, 11, 19, 13, 21, 43, 29],
    (9,1): [1, 9, 77, 45, 47, 61, 7, 87, 43, 51, 183, 107, 103, 119, 239, 109, 27, 15, 53, 5, 11, 3, 57, 29, 63, 255, 123, 175, 125, 75, 219, 187, 171, 223, 191, 127, 55, 23, 111, 79, 93, 41, 17, 21, 37, 19, 25, 35, 117, 59, 91, 83, 85, 39, 95, 31, 13, 73],
    (9,2): [3, 23, 39, 5, 85, 171, 55, 11, 37, 45, 63, 43, 77, 109, 111, 95, 175, 15, 123, 127, 93, 73, 19, 35, 17, 29, 117, 223, 219, 125, 83, 87, 79, 191, 61, 13, 21, 53, 119, 103, 7, 31, 47, 41, 91, 59, 107, 75, 25, 51, 187, 239, 183, 27, 9, 57],
    (9,3): [7, 25, 41, 87, 187, 93, 23, 95, 91, 117, 109, 219, 183, 27, 125, 77, 75, 79, 31, 21, 35, 37, 73, 19, 39, 43, 47, 45, 83, 111, 51, 55, 171, 11, 15, 123, 175, 85, 29, 59, 57, 53, 63, 119, 103, 107, 61, 13],
    (9,4): [15, 31, 117, 29, 83, 103, 107, 171, 85, 57, 51, 75, 45, 91, 61, 87, 43, 23, 53, 55, 93, 59, 47, 79, 109, 27, 39, 77],

}

def rot(x,n,i):
    return (x >> i) | ((x&((1<<i)-1))<<(n-i))
def verify(n,r,P):
    ring=set(range(n))
    v=[x for x in range(1<<n) if r<=x.bit_count()<=n-r and
       x==min(rot(x,n,i) for i in ring)]
    assert sorted(P)==v
    s={0}
    for a,b in zip(P,P[1:]+P[:1]):
        t={i for i in ring if 1<=(a^rot(b,n,i)).bit_count()<=2}
        s={(i+j)%n for i in s for j in t}
    assert s==ring
    print(n,r,len(P),'orbits, shifts',sorted(s))

def verify_markers(n):
    m=n//2
    p={11:[1,2,3,4],13:[1,2,3,6],15:[1,2,4,7]}.get(n)
    if not p:
        p=[1<<j for j in range(n.bit_length())]
        if n==p[-1]+1:p[-1]=7
    s={0}
    X=[]
    for d in p:
        assert gcd(n,d)==1
        s|={(i+d)%n for i in s}
        a,x,b=[sum(1<<(d*j%n) for j in range(k)) for k in (m-1,m,m+1)]
        for w in (a,b):
            assert (x^w).bit_count()==1
            assert min((x^rot(w,n,i)).bit_count() for i in (d,n-d))==1
        X.append(x)
    assert len(s)==n
    assert all(min((x^rot(y,n,i)).bit_count() for i in range(n))>=4 for x,y in combinations(X,2))

def two_connected(G):
    # Tarjan articulation test, with an explicit traversal stack.
    root=min(G)
    stack=[(root,iter(G[root]))]
    parent={root:None}
    number={root:0}
    low={root:0}
    while stack:
        a,it=stack[-1]
        b=next(it,None)
        if b is None:
            stack.pop()
            p=parent[a]
            if p is not None:
                assert p==root or low[a]<number[p],('articulation',p)
                low[p]=min(low[p],low[a])
        elif b not in number:
            low[b]=number[b]=len(number)
            parent[b]=a
            stack.append((b,iter(G[b])))
        elif parent[a]!=b:
            low[a]=min(low[a],number[b])
    assert len(number)==len(G) and list(parent.values()).count(root)==1

def check_pruning(n):
    # Independent construction of every pruned graph in the stated range.
    m=n//2
    D={}
    short=set()
    for x in range(1<<n):
        if x in D:continue
        R={rot(x,n,i) for i in range(n)}
        D.update((a,x) for a in R)
        if len(R)<n:short.add(x)
    p={11:[1,2,3,4],13:[1,2,3,6],15:[1,2,4,7],17:[1,2,4,8,7],
       19:[1,2,4,8,16]}[n]
    M={}
    for d in p:
        a,x,b=[D[sum(1<<(d*j%n) for j in range(k))] for k in (m-1,m,m+1)]
        M[x]={a,b}
    V=set(D.values())
    E={x:{D[x^(1<<i)] for i in range(n)} for x in V}
    for r in range(1,m):
        B={x for x in V if r<=x.bit_count()<=n-r}
        C=B-short-set(M)
        two_connected({x:E[x]&C for x in C})
        assert all(len(E[x]&C)>=2 for x in B&short)
        G={x:E[x]&B for x in B}
        for x in M:
            assert M[x]<=G[x]
            for y in G[x]-M[x]:
                G[y].remove(x)
            G[x]=M[x]
        two_connected(G)
    print('marker-deleted cores and pruned graphs 2-connected',n,'widths',m-1)

if __name__=='__main__':
    assert __debug__
    for n in (5,7,9):
        for r in range(1,n//2+1):
            verify(n,r,CERTS[n,r])
    for n in range(11,302,2):
        verify_markers(n)
    print('marker tests at all odd lengths 11 through 301 passed')
    for n in range(11,20,2):check_pruning(n)
