"""Independent small instances of the deletion lemma and the insertion table."""
from itertools import combinations
from regular_check import group
def deletions():
    count=0
    for n in range(3,9):
        args=[()]
        if n in (4,8): args.append(('xor',))
        if n==6: args.append((-1,0))
        if n==8: args += [(1,0),(-1,0),(-1,2)]
        for arg in args:
            mul=group(n,*arg)
            for size in range(3,n+1):
                for vals in combinations(range(n),size):
                    S=set(vals)
                    orbit={frozenset(mul(g,x) for x in vals[1:]) for g in range(n)}
                    same=all(frozenset(S-{x}) in orbit for x in S)
                    H={g for g in range(n) if mul(g,vals[0]) in S}
                    coset=all(mul(g,h) in H for g in H for h in H)
                    assert coset==same
                    count+=1
    print('Deletion subsets',count)

def insert():
    edges=[(0,1),(1,2),(2,3),(3,4),(1,6),(3,6),(2,5)]
    adj=lambda x,y:(x,y) in edges or (y,x) in edges
    square=lambda x,y:adj(x,y) or any(adj(x,z) and adj(z,y) for z in range(7))
    rows=['0246351','0152463','0125364','1064253','152463','125364','315264','15263','01 35264','0253 164','0264 153']
    pairs=['01','03','04','13','13','14','34','13','01 34','03 14','04 13']
    for i,(rs,ps) in enumerate(zip(rows,pairs)):
        assert [r[0]+r[-1] for r in rs.split()]==ps.split()
        freeze=[] if i<4 or i>=8 else [0,4] if i==7 else [0]
        assert sorted(freeze+list(map(int,rs.replace(' ',''))))==list(range(7))
        for r in rs.split(): assert all(square(int(u),int(v)) for u,v in zip(r,r[1:]))
    print('Insertion rows',len(rows))
deletions()
insert()
