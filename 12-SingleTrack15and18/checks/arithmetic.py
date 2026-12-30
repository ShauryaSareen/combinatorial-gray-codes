"""Support calculations and finite stress tests. No symbolic algebra packages."""
from itertools import combinations, product
from math import gcd, isqrt, prod
if not __debug__: raise RuntimeError('disable optimization')
def prime(x):return x>1 and all(x%j for j in range(2,isqrt(x)+1))
def F(n,k,r):return pow(2,n-k,r)<<k
def audit(n,P):
    q=P
    a=b=0
    while q%2==0:a+=1;q//=2
    while q%3==0:b+=1;q//=3
    m=P//q
    assert gcd(q,n)==gcd(q,m)==1 and P==2**a*3**b*q
    u=q*pow(q,-1,m)
    assert gcd(u,n)==1 and gcd(u,P)==q and u%m==1
    # Every valuation of d such that 3^(b-1) does not divide d gives the collision.
    assert all((P//3)%gcd(6*(P//3**b)*3**v,P)==0 for v in range(b-1))
    print('n',n,'deficit',2**n-P,'v2,v3',a,b,'q',q,'m',m,'slice size',m//n,'u',u)
    return q,m
for n in (15,18,54,162):
    N=1<<n
    top=N//(2*n)*(2*n)
    print('grid',n,top,'loss',N-top)
    if n==15:
        assert top==32760 and N-top==8 and N-2**5-2**3+2==32730
        continue
    assert {k for k in range(n) if gcd(k,n)==1}=={k for k in range(n) if k%6 in (1,5)}
    assert all(gcd(1+6*k,n)==1 for k in range(n))
    qt,mt=audit(n,top)
    if n==18:
        assert (qt,mt)==(809,324) and prime(qt) and top==262116 and top-36==262080
        assert gcd(top//36,n)==9
        for k,r in [(3,809),(3,9),(5,3)]:
            print('F',n,k,r,F(n,k,r));assert F(n,k,r)>28
        for mod,r in [(9,9),(809,809),(27,3),(2,2)]:
            assert all((top//r)%gcd(6*d,top)==0 for d in range(top) if d%mod)
        assert all(108//gcd(108,d)>18//gcd(18,d) for d in range(1,108))
        assert all((9*d)%324==162 and (2*d)%36==0 for d in range(0,324,9) if d%4==2)
        print('collision implications for every difference, projected opposition, all 107 nonzero shifts PASS')
        continue
    assert mt=={54:108,162:2916}[n]
    k=(n+11)//12
    assert F(n,k,3)>N-top
    print('top-only K, cost and next loss',k,F(n,k,3),N-top+2*n)
    K=n//6
    D=F(n,K,3)
    bound=(N-D)//(2*n)*(2*n)
    print('uniform K, loss, rounded, number eliminated',K,D,N-bound,(top-bound)//(2*n))
    assert N-bound=={54:1108,162:268435540}[n]
    q,m=audit(n,bound)
    if n==162:
        assert q%50513==0 and q>50513 and m//n==18
        print('composite witness 50513 times',q//50513)
        continue
    factors=[2]*4+[3,653,14533,366173]
    assert q==166799986198897 and q-1==prod(factors) and all(map(prime,factors))
    assert pow(10,q-1,q)==1
    residues=[pow(10,(q-1)//s,q) for s in sorted(set(factors))]
    assert 1 not in residues
    print('q-1',factors,'10 order residues',residues,'costs',F(54,11,3),F(54,3,q))
    assert min(F(n,11,3),F(n,3,q),2**27)>1108 and N-bound+108==1216
# Signed projections. Reduce X^(2r+j) to -X^j-X^(r+j) in Z[i].
def key(pair,r):
    c=[0j]*(2*r)
    for x,y in pair:
        i=y%r
        s=(1,1j,-1,-1j)[x]
        if y<2*r:c[y]+=s
        else:c[i]-=s;c[i+r]-=s
    return tuple(c)
for g in [1,2]:
    seen=set(); zero=0
    for pair in combinations(product(range(4),range(27)),2):
        (x,y),(a,b)=pair
        if gcd(x-a,4)!=g:continue
        val=key(pair,9)
        if not any(val):
            assert g==2 and y==b
            zero+=1
        else:
            assert val not in seen
            seen.add(val)
    print('54 separation gcd',g,'nonzero signatures',len(seen),'zero',zero)
    assert (len(seen),zero)=={1:(2916,0),2:(1404,54)}[g]
# Local 18-head test for any two marks at one y mod 9. Compressed y indexes
# 0..8 encode y0 + 9*j. On this fibre the top triples have compressed step 3.
pairs=[p for p in combinations(product(range(4),range(9)),2) if p[0][0]!=p[1][0]]
def vector(p,t):
    return tuple(sum(t**x for x,b in p if b==y) for y in range(9))
def flat(v):return v[:3]==v[3:6]==v[6:]
def diff(v,w):return tuple(a-b for a,b in zip(v,w))
seen={}
for p in pairs:
    v=vector(p,1j)
    assert flat(v)==(not any(v))
    sig=key(p,3)
    if sig in seen:
        assert seen[sig]==v
    else:seen[sig]=v
for p,r in combinations(pairs,2):
    if key(p,3)!=key(r,3):continue
    assert vector(p,1j)==vector(r,1j)
    assert all((x+2)%4==a and y==b for (x,y),(a,b) in (p,r))
    assert not flat(diff(vector(p,-1),vector(r,-1)))
    if flat(diff(vector(p,1),vector(r,1))):assert p[0][1]==r[0][1]
print('18 fibres',len(pairs),'distinct two-fibre comparisons',len(pairs)*(len(pairs)-1)//2)
# Nonunit negative control: even n and an odd forbidden multiplier divisible by 3.
for n in (18,54,162):
    N=2*n
    A=range(0,N,2);E=[0,1]
    assert all((len({(u*a+e)%N for a in A for e in E})==N)==(gcd(u,n)==1) for u in range(1,N+1))
    print('nonunit failures and all allowed classes on subgroup example',n,'PASS')
print('PASS')
