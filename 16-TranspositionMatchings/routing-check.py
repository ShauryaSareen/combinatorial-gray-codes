"""Exact parameter arithmetic. The independent pairing check is shared."""
from math import comb
from fractions import Fraction as F
def cap(n):
    assert n>=24
    D=comb(n,2)-6
    R=D-4*(n-1)
    def bad(k):
        return 24*comb(2*k,2)//(10*n*(n-1)*(n-2))
    lo,hi=0,R+1
    while hi-lo>1:
        u=(lo+hi)//2
        if u+bad(u)<=R:lo=u
        else:hi=u
    assert lo+bad(lo)<=R<hi+bad(hi)
    assert 24*R*D < (F(n,4)-2)*n**4
    assert comb(n,2)-R-2>4*(n-1)
    return (n,2*lo,bad(lo))
for n in range(24,10001):
    x=cap(n)
    if n in [24,25,30,50,100,1000,10000]:print('n',n,'guaranteed even hole budget',x[1],'discard bound',x[2])
