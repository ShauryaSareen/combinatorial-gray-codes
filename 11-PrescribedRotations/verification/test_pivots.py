"""Check the displayed pivots, edge witnesses and orders, not the repair algorithm."""
def left(w,k):
    return w[k:]+w[:k]
def rank(w):
    p=r=0
    for a in w:
        p^=int(a)
        r=2*r+p
    return r
def step(x,y):
    return len(x)==len(y) and sum(a!=b for a,b in zip(x,y))==1
for seq,r in [([1,3,7,15,11,5],1),([3,7,5,11],2)]:
    def orb(x):
        w=f'{x:05b}'
        return min(left(w,k) for k in range(5))
    assert len(set(map(orb,seq)))==len(seq)
    assert set(map(orb,seq))=={orb(x) for x in range(32) if r<=x.bit_count()<=5-r}
    for x,y in zip(seq,seq[1:]+seq[:1]):
        assert any(step(orb(x),left(orb(y),k)) for k in range(5))
for n in range(7,82,2):
    E='1'+'0'*(n-1)
    F=E[:-1]+'1'
    G='10'+'1'*(n-3)+'0'
    H=G[:-1]+'1'
    A=[('1'+'0'*z+'1'*(n-z-2)+'0','1'+'0'*z+'1'*(n-z-4)+'010',2) for z in range(2,n-4,2)]
    A+=[('1'+'0'*(n-3)+'10','1'+'0'*(n-4)+'110',2)]
    C=[('10'+'1'*(n-5)+'011','10'+'1'*(n-5)+'010',4)]
    C+=[('1'+'0'*z+'10'+'1'*(n-z-3),'1'+'0'*z+'10'+'1'*(n-z-4)+'0',2) for z in range(3,n-5,2)]
    C+=[('1'+'0'*(n-4)+'101','1'+'0'*(n-4)+'100',3)]
    for start,end,pairs in [(E,H,C),(F,G,A)]:
        last=end
        previous=end
        for x,y,k in pairs:
            assert len(x)==len(y)==n
            assert all(rank(w)==max(rank(left(w,j)) for j in range(n)) for w in (x,y))
            assert rank(start)>rank(x)==rank(y)+1>rank(previous)+1
            assert step(last,x)
            last=left(y,n-k)
            previous=x
        assert step(last,start)
print('Both cycles at n=5 and all pivot pairs for odd n=7..81 passed.')
