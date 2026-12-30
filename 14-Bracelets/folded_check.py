"""Finite bases and structural checks for folded bracelets. Python 3.10+, standard library."""
from itertools import combinations
from functools import lru_cache
import sys
sys.setrecursionlimit(200000)
if not __debug__:
    raise SystemExit("Enable assertions (omit -O).")


def graph(n, fold):
    N = 1 << n
    allbits = N - 1
    owner = [-1] * N
    ranks, mixed, reps = [], [], []
    even = sum(1 << i for i in range(0,n,2))
    odd = allbits ^ even
    for a in range(N):
        if owner[a] >= 0:
            continue
        i = len(reps)
        reps.append(a)
        k = a.bit_count()
        x = a
        if fold and 2*k > n:
            x ^= allbits
            k = n - k
        ranks.append(k)
        mixed.append(bool(x & even and x & odd))
        mirror = int(f"{a:0{n}b}"[::-1], 2)
        for y in (a,mirror):
            for j in range(n):
                assert owner[y] in (-1,i)
                owner[y] = i
                if fold:
                    assert owner[y ^ allbits] in (-1,i)
                    owner[y ^ allbits] = i
                y = ((y<<1) & allbits) | (y>>(n-1))
    G = [{owner[a ^ (1 << j)] for j in range(n)} - {i} for i,a in enumerate(reps)]
    assert all(i in G[j] for i,S in enumerate(G) for j in S)
    return G, ranks, mixed, owner


def endpoints(n,fold):
    G,R,_,_ = graph(n,fold)
    sq = [(S | set().union(*(G[j] for j in S))) - {i} for i,S in enumerate(G)]
    # Exact recurrence with a deterministic first successful successor.
    answers = 0
    failures = []
    for target in range(len(G)):
        @lru_cache(None)
        def find(i,left):
            if not left:
                return (i,) if i == target else ()
            if i == target:
                return ()
            for j in sorted(sq[i]):
                if left >> j & 1:
                    tail = find(j,left ^ (1<<j))
                    if tail:
                        return (i,) + tail
            return ()
        for start in range(target):
            result = find(start, ((1<<len(G))-1) ^ (1<<start))
            if not result:
                failures.append(tuple(sorted([R[start],R[target]])))
                continue
            assert result[0] == start and result[-1] == target
            assert sorted(result) == list(range(len(G)))
            assert all(y in sq[x] for x,y in zip(result,result[1:]))
            answers += 1
        find.cache_clear()
    assert failures == ([(1,2)] if n==3 and not fold else [])
    print(f"base {'folded' if fold else 'ordinary'} n={n}: vertices={len(G)}, "
          f"feasible endpoint pairs={answers}, failures by ranks={failures}")


def two_connected(G,S):
    # Standard low-link test. A tree child without a strict back edge above
    # its nonroot parent would separate the subtree upon parent deletion.
    time = {}
    def visit(i,parent):
        time[i] = low = len(time)
        children = 0
        for j in G[i] & S:
            if j == parent:
                continue
            if j not in time:
                children += 1
                d = visit(j,i)
                assert parent is None or d < time[i], ("cut",i)
                low = min(low,d)
            else:
                low = min(low,time[j])
        if parent is None:
            assert children <= 1
        return low
    visit(min(S),None)
    assert len(time) == len(S) >= 4


def structure(n):
    m = n//2
    G,R,M,own = graph(n,True)
    allv = set(range(len(G)))
    B = {i for i in allv if M[i]}
    A = allv - B
    L = {i for i in B if len(G[i] & B) == 1}
    if m % 2:
        assert not L
    else:
        q = own[int("0011"*(m//2),2)]
        assert L == {q}
        d, = G[q] & B
        assert R[d] == m-1
        assert len({j for j in G[d] & B if R[j]==m-2}) >= 2
    for C in ([B] if not L else [B-L, B-L-{d}]):
        two_connected(G,C)
        for i in C:
            if R[i] == m:
                assert len(G[i] & C) >= 2
            if R[i] < m-1:
                assert any(R[j] == R[i]+1 for j in G[i] & C)
            if R[i] == 2:
                assert len(G[i] & C) >= 2
                assert all(R[j]==3 for j in G[i] & C)
    assert sum(R[i]==2 for i in B)>=3
    used = set()
    for i in A:
        if R[i] in (0,m):
            continue
        T = {j for j in G[i] & B if R[j] == R[i]+1}
        assert T and not (used & T)
        used.update(T)
    for i in B:
        if R[i] in (2,3):
            assert any(R[j]==R[i]-1 for j in G[i] & A)
    # Independently identify the induced pure graph with ordinary bracelets.
    O,_,_,owners = graph(m,False)
    images = [None] * len(O)
    for s,j in enumerate(owners):
        i = own[sum(1<<(2*t) for t in range(m) if s>>t & 1)]
        assert images[j] in (None,i)
        images[j] = i
    assert set(images)==A and len(A)==len(O)
    assert all({images[j] for j in O[k]} == (G[i] & A) for k,i in enumerate(images))
    print(f"structure n={n}: A={len(A)}, B={len(B)}, mixed leaves={len(L)}, "
          f"mixed rank-two classes={sum(R[i]==2 for i in B)}. Passed.")


if __name__ == "__main__":
    for n in range(1,7):
        endpoints(n,False)
    for n in range(1,9):
        endpoints(n,True)
    for n in range(10,21,2):
        structure(n)
