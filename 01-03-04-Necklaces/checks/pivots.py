"""Apply each printed pivot to the actual repaired order and check closure."""
from binary_base import build
def pivot_cycle(n,r,base=None):
    W,I,L,Z=base or build(n)
    def num(s):return I[int(s,2)]
    if r==1:
        pairs=[('10'+'1'*(n-5)+'011','10'+'1'*(n-5)+'010')]
        for z in range(3,n-5,2):
            a='1'+'0'*z+'10'
            pairs.append((a+'1'*(n-z-3),a+'1'*(n-z-4)+'0'))
        a='1'+'0'*(n-4)
        pairs.append((a+'101',a+'100'))
    else:
        pairs=[]
        for z in range(2,n-4,2):
            a='1'+'0'*z
            pairs.append((a+'1'*(n-z-2)+'0',a+'1'*(n-z-4)+'010'))
        a='1'+'0'*(n-4)
        pairs.append((a+'010',a+'110'))
    P=L[r:-r]
    def adjacent(i,j):return any(I[W[i]^(1<<k)]==j for k in range(n))
    last=len(P)
    for s,t in pairs:
        assert len(s)==len(t)==n
        a,b=num(s),num(t)
        k=P.index(a)
        assert W[a]==int(s,2) and W[b]==int(t,2) and a not in Z and b not in Z
        assert k<last and P[k+1]==b and adjacent(P[-1],a)
        P[k+1:]=P[:k:-1]
        last=k
    assert adjacent(P[-1],P[0])
    return [W[i] for i in P]
