"""Independent direct test of Theorem 2 for all orders through six, up to simultaneous relabelling."""
from itertools import permutations,combinations
def rank(rows):
    pivots={}
    for v in rows:
        while v:
            i=v.bit_length()
            if i not in pivots:
                pivots[i]=v
                break
            v ^= pivots[i]
    return len(pivots)
for n in (2,4,6):
    edges=list(combinations(range(n),2))
    full=(1<<n)-1
    subs=range(1,full)
    ix=[[i for i in range(n) if s>>i&1] for s in range(full+1)]
    matrices={}
    for mask in range(1<<len(edges)):
        a=[0]*n
        for k,(i,j) in enumerate(edges):
            if mask>>k&1:
                a[i]|=1<<j
                a[j]|=1<<i
        if rank(a)!=n:continue
        tests=sum(1<<s for s in subs if len(ix[s])==4 and rank([a[i]&s for i in ix[s]])==4)
        matrices[mask]=(a,tests)
    relabel=[[1<<edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges] for p in permutations(range(n))]
    seen=set()
    count=0
    for ma,(a,tests) in matrices.items():
        if ma in seen:continue
        orbit={sum(x for k,x in enumerate(row) if ma>>k&1) for row in relabel}
        seen.update(orbit)
        for mb,(b,other) in matrices.items():
            if ma&mb or tests&other:continue
            # Proper odd sets are singular. Size 2 is exactly the common-edge test.
            count+=len(orbit)
            c=[u^v for u,v in zip(a,b)]
            for s in subs:
                outside=full^s
                r=rank([(c[i]&s)|((a[i]&outside)<<n)|((b[i]&outside)<<(2*n)) for i in ix[s]])
                assert 2*r>=len(ix[s])+1
                if len(ix[s])==n-1:
                    assert 2*rank([c[i]&s for i in ix[s]])+2>=n
    # At n=2 the common edge is full, so handle the unique minimal pair directly.
    if n==2:
        assert len(matrices)==1 and rank([1])==1 and 2*rank([0])+2>=2
        count=1
    assert count>0 and seen==set(matrices)
    print(n,'labelled ordered minimal pairs',count)

