"""Check the new four-vertex ears and surviving direction sets. Python 3.10+."""
from math import gcd
from itertools import combinations
def check(n):
    m=n//2; U=[d for d in range(1,m+1) if gcd(d,n)==1]
    def mask(v):return sum(1<<(i%n) for i in v)
    def shift(x,d):
        d%=n
        return ((x<<d)|(x>>(n-d)))&((1<<n)-1)
    def times(d):return mask(i*d for i in range(m))
    X=times(1)
    for d in U[1:]:
        assert min((X^shift(times(d),i)).bit_count() for i in range(n))>=6
    allkeys=set()
    for d in U:
        x=times(d);u=x|mask([m*d]);v=x|mask([(m+1)*d]);t=v^1
        for a in [u,x,v,t]:
            orbit={shift(a,i) for i in range(n)}
            assert len(orbit)==n and a.bit_count() in (m,m+1)
            assert min(orbit) not in allkeys
            allkeys.add(min(orbit))
        for a,b,h in [(x,u,1),(x,t,2)]:
            assert all((a^shift(b,i)).bit_count()==h for i in (0,-d))
        assert (x^v).bit_count()==(v^t).bit_count()==1
    def sums(omit):
        S={0}
        for d in U:
            if d not in omit:S|={(v+d)%n for v in S}
        assert len(S)==n
    tested=0
    for k in range(3):
        if 2*(k+3)<m and (n-1)*(2*n)**k < 3**k * 2**len(U) and (k<2 or n<=55):
            for omit in combinations(U,k):sums(omit);tested+=1
    print(n,len(U),'directions,',tested,'omission sets')
if __name__=='__main__':
    for n in range(27,152,2):check(n)
