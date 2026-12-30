"""Independent linear-system test without enumeration of child tuples."""
from random import Random
from collections import Counter
from local import relations,innovation
from local import rank
rng=Random(6401)
def annihilator(L):
    return [x for x in range(1,16) if all(not (x&y).bit_count()%2 for y in L)]
def cost(L,o):
    if L=={0}:return rng.choice([0,0,0,1])
    if o and L=={0,6,9,15}:return 1
    return 3 if L=={0,2,4,6} else 2
def model(seq,colors,lam,C):
    m=len(seq);v=4*m
    eq=[]
    # Impose all annihilating forms on the disjoint child variables.
    for i,L in enumerate(seq):eq.extend(r<<(4*i) for r in annihilator(L))
    t=[1]+[4<<(4*i) for i in range(m)]
    shift=[sum(t[j] for j in adj) for adj in lam]
    for j in range(1,m):
        eq.extend([t[j]^(1<<(4*j)),shift[j]^(2<<(4*j))^(8<<(4*j-4))])
    ends=[1,2^shift[0],t[m],(8<<(v-4))^shift[m]]
    r=rank(eq+ends);p=v-r;c=sum(C)-2*p
    runs=sum(x>0 and (i==0 or not C[i-1]) for i,x in enumerate(C))
    assert c>=runs
    outputs=r-rank(eq+[ends[0],ends[3]])
    assert c-2*outputs>=-1
    if c==1:
        span={0}
        for i,z in enumerate(ends):
            # Determine the image by testing its annihilator below.
            span|={x^(1<<i) for x in span}
        def dot(x):return sumxor(ends[j] for j in range(4) if x>>j&1)
        A=[x for x in span if rank(eq+[dot(x)])==rank(eq)]
        L=set(annihilator(A))|{0}
        a=[i for i,h in enumerate(C) if h]
        assert runs==1 and len(a)%4==1 and all(C[i]==1 for i in a)
        O={0,6,9,15}
        if len(a)>1:assert all(seq[i]==O and colors[i]!=colors[i+1] for i in a)
        assert L==(O if len(a)==m else {0})
    # Direct kernel dimensions for both recordings on closed inputs.
    T=eq+ends
    z=sum(bool(C[i]) and rank(T+[t[i+1]])==r for i in range(m))
    # Check a reversed observation and the forward one by computing
    # the dimension of the full projection after t_g is killed.
    invisible=0
    for g in (0,1):
        given=[x for x,b in zip(t,colors) if b==g]
        cond=T+given
        tracked=[(2 if colors[i]==g else 1)<<(4*i) for i in range(m)]
        tracked+=[(8 if colors[i+1]==g else 4)<<(4*i) for i in range(m)]
        gain=rank(cond+tracked)-rank(cond)
        for rev in (0,1):
            total=0
            for i,L in enumerate(seq):
                a,b=(colors[i]==g,colors[i+1]==g)
                if rev:a,b=b,a; L={((x&3)<<2)|(x>>2) for x in L}
                total+=innovation(L,a,b)
            assert gain<=total
            if c==1:assert total==0
    
    for g in [0,1]:
        obs=[x for x,b in zip(t,colors) if b==g]
        for i,L in enumerate(seq):
            if innovation(L,colors[i]==g,colors[i+1]==g):
                obs.append((8 if colors[i+1]==g else 4)<<(4*i))
        f=v-rank(T+obs);invisible+=f
        assert p<=f+len(obs)
    assert invisible<=z-runs
    assert 2*p<=sum(C)-z+invisible
    return c,runs,invisible
def sumxor(seq):
    z=0
    for i in seq:z^=i
    return z
if __name__=='__main__':
    assert {int(format(x,"04b")[::-1],2) for x in (0,5)}=={0,10}
    for k in [0,1,2,7,16]:
        seq=[{0,8}]+[{0,10}]*k+[{0,2}]
        m=len(seq)
        assert model(seq,[0]*(m+1),[[] for i in range(m+1)],[2]*m)==(2*m-2,1,1)
    print('basis reversal and five coupled dual tests passed')
    O={0,6,9,15}
    for l,r in [(0,0),(1,0),(0,1),(1,1)]:
        seq=[{0}]*l+[O]*5+[{0}]*r
        C=[0]*l+[1]*5+[0]*r
        col=[0]*l+[0,1,0,1,0,1]+[1]*r
        adj=[[] for x in col]
        for i in range(l,l+6):
            for j in range(i+1,l+6):
                if col[i]==col[j]:adj[i].append(j);adj[j].append(i)
        assert model(seq,col,adj,C)==(1,1,0)
    print('four placements of the tight run passed')
    pool=list(relations())
    for m in (2,3,5,8,15,28):
        count=Counter()
        for _ in range(500):
            colors=[rng.randrange(2) for i in range(m+1)]
            adj=[[] for i in colors]
            for i in range(m):
                for j in range(i+2,m+1):
                    if colors[i]==colors[j] and rng.randrange(2):
                        adj[i].append(j);adj[j].append(i)
            seq=[rng.choice(pool+[{0},{0,6,9,15}]*3) for i in range(m)]
            C=[cost(L,colors[i]^colors[i+1]) for i,L in enumerate(seq)]
            c,r,d=model(seq,colors,adj,C)
            count['tight']+=c==r
            count['across inactive']+=any(any(not C[k] for k in range(i,j)) for i,A in enumerate(adj) for j in A if i<j)
            count['invisible']+=d!=0
        print(m,sorted(count.items()))
