from star import odd, lace, permutations
def edge(x,y):
    return x[0]!=y[0] and sorted(x)==sorted(y) and sum(a!=b for a,b in zip(x,y))==2
for r in range(4,7):
    u=tuple(range(r))
    tested=0
    for v in permutations(u):
        if not odd(v):continue
        for sizes in ([6]*(1 if r==4 else r),[8]*(1 if r==4 else r)):
            p,gs=lace(u,v,0,u,iter(sizes))
            assert set(p)==set(permutations(u)) and len(p)==len(set(p))
            assert p[0]==u and p[-1]==v and all(edge(a,b) for a,b in zip(p,p[1:]))
            assert list(map(len,gs))==sizes and len(set(sum(gs,[])))==sum(sizes)
            ix={x:i for i,x in enumerate(p)}
            for g in gs:
                assert all(edge(a,b) for a,b in zip(g,g[1:]+g[:1]))
                assert all(ix[a]^ix[b]==1 for a,b in zip(g[::2],g[1::2]))
            tested+=1
    print(r,tested,'rooted paths checked')
