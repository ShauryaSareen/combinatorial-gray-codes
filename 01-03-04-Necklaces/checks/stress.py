"""Brute-force interface existence, simultaneous-action corners and parity checks."""
from functools import lru_cache
from itertools import product,pairwise
from math import gcd
import lift

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def shift(w, i):
    return w[i:]+w[:i]


def fixed(w):
    return [s for s in range(len(w)) if shift(w,s)==w]


@lru_cache(None)
def ends(x,b):
    """Enumerate all fine maps and reject those not fixed by the coarse stabilizer."""
    if b%2:
        options = [(1,b-1) if t else (0,) for t in x]
    else:
        options = [(2*t,2*t+1) for t in x]
    stab = fixed(x)
    return [u for u in product(*options) if all(shift(u,s)==u for s in stab)]


def boundaries(n,b):
    count = impossible = 0
    radix = 2 if b%2 else b//2
    for x in product(range(radix),repeat=n):
        for i,v in enumerate(x):
            for delta in (-1,1):
                if v+delta not in range(radix):
                    continue
                y = x[:i]+(v+delta,)+x[i+1:]
                assert len(fixed(x))==1 or len(fixed(y))==1
                if delta==-1 and (len(set(x))==1 or len(set(y))==1):
                    continue
                constrained = b%2 and delta==-1 and sum(x)==len(fixed(x))
                # Do not call the construction's interface selector.
                ok = False
                for u in ends(x,b):
                    if sum(u)%2 != (b+1)%2:
                        continue
                    w = u[:i]+(u[i]+delta,)+u[i+1:]
                    if w in ends(y,b) and sum(w)%2 == b%2:
                        ok = True
                        break
                assert ok != bool(constrained), (x,y,b)
                count += int(ok)
                impossible += int(not ok)
    ends.cache_clear()
    print('edge',n,b,count,impossible,flush=True)


def simultaneous(n,h,b):
    ell = n//h
    flags = list(product((0,1),repeat=ell))
    total = sum(b**(ell*gcd(h,k)) for k in range(h))//h
    pairs = 0
    for s,t in product(flags,repeat=2):
        if sum(i!=j for i,j in zip(s,t))%2==0:
            continue
        p = lift.corner(b,h,s,t)
        assert len(p)==total
        assert all(sum(abs(i-j) for i,j in zip(u,v))==1 for u,v in pairwise(p))
        assert all(0<=v<b for x in p for v in x)
        for z,w in ((s,p[0]),(t,p[-1])):
            assert w == tuple((b-1)*v for v in z for i in range(h))
        def image(w,k):
            return tuple(w[j*h+(i+k)%h] for j in range(ell) for i in range(h))
        assert len({min(image(w,k) for k in range(h)) for w in p})==total
        pairs+=1
    print('corners',ell,h,b,pairs,total,flush=True)
    lift.corner.cache_clear()


def parity(n,b):
    classes = {min(shift(w,i) for i in range(n)) for w in product(range(b),repeat=n)}
    difference = sum((-1)**sum(w) for w in classes)
    fixed_sum = 0
    for s in range(n):
        h = gcd(n,s)
        fixed_sum += sum((-1)**((n//h)*t) for t in range(b))**h
    assert n*difference==fixed_sum
    assert (difference<=1) == (n%2==1 or (n,b)==(2,2))
    print('parity',n,b,difference,flush=True)


for size,max_n in [(3,9),(4,7),(5,9),(6,5),(8,5),(10,3)]:
    for n in range(3,max_n+1,2):
        boundaries(n,size)
for spec in [(3,1,4),(5,1,2),(6,3,2),(9,3,2),(6,3,4),(10,5,2),(9,9,2)]:
    simultaneous(*spec)
for n in range(1,9):
    for b in range(2,5):
        parity(n,b)
