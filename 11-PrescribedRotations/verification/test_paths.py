"""Independent checks of switches, parity masks, exact cut counts and repair.
Run from this directory with Python >=3.10, NumPy and SciPy, assertions on.
No files, randomness, HTTP or Lean installation required."""
from math import gcd, comb
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix, bmat, diags
from scipy.sparse.linalg import spsolve

def switches(n):
    m=n//2
    D=[d for d in range(1,m+1) if gcd(d,n)==1]
    sums={0}
    paths=[]
    for d in D:
        x=sum(1<<((i*d)%n) for i in range(m))
        y=x | (1<<(m*d%n))
        z=y ^ (1<<d)
        assert (x | (1<<(n-d))) == (y>>d | (y%2**d)<<(n-d))
        paths.append((x,y,z))
        sums |= {(a+d)%n for a in sums}
    return paths,len(sums)
def rots(x,n):
    for _ in range(n):
        yield x
        x=(x>>1)|((x&1)<<(n-1))
def long_tests():
    for n in range(53,302,2):
        paths,s=switches(n)
        assert s==n
        # Scale one interval to the unit step. Compare all other translates.
        base=paths[0][0]
        assert min((base^t).bit_count() for x,_,_ in paths[1:] for t in rots(x,n))>6
        for w in paths[0]:
            assert len(set(rots(w,n)))==n
            assert all((w^t).bit_count()>2 or min(i,n-i)<=3 for i,t in enumerate(rots(w,n)))
        for p in range(3,n+1,2):
            if n%p==0:
                q=n//p
                # Exact minimum distance to an arbitrary p-fold repeat.
                a=[sum((base>>i)&1 for i in range(j,n,q)) for j in range(q)]
                assert sum(min(v,p-v) for v in a)>6
    print('interval separation, periods and shifts passed for all odd n = 53..301')

def band(n,r,mode):
    words=[x for x in range(1<<n) if r<=x.bit_count()<=n-r]
    orbit={x:min(rots(x,n)) for x in words}
    sizes=Counter(orbit.values())
    short=sorted(x for x in sizes if sizes[x]<n)
    def bit(x): return x.bit_count()%2
    def nbr(x):
        for i in range(n):
            t=x^(1<<i)
            if t in orbit:yield t
    W={i:F(1+(-1)**(i-r)*F(comb(n-1,r-1),comb(n-1,i)),n) for i in range(r,n-r)}
    for i in range(r,n-r+1):
        assert i*W.get(i-1,0)+(n-i)*W.get(i,0)==1
    assert all(F(1,n*n)<=w<=F(2,n) for w in W.values())
    keep=set(short) if mode=='all' else set()
    if mode=='pair':
        keep={next(x for x in short if bit(x)==b) for b in (0,1)}
    if mode=='mixed':
        keep=set(short)-{next(x for x in short if bit(x)==1)}
    paths=[]
    for x in sorted(keep):
        near=sorted({orbit[t] for t in nbr(x)})
        paths.append((near[0],x,near[-1]))
    switches_n,s=switches(n)
    paths.extend(tuple(orbit[t] for t in p) for p in switches_n)
    assert s==n
    assert len(set(v for p in paths for v in p))==3*len(paths)
    V=set(sizes)-(set(short)-keep)
    if mode=='mixed':
        # Stress beyond the theorem's small-size budget. Delete one full
        # even orbit, then prescribe a directed edge and extend at its end.
        free=V-set(short)-set(v for p in paths for v in p)
        d=min(x for x in free if bit(x)==0)
        V.remove(d)
        free.remove(d)
        a=min(free)
        free.remove(a)
        x=min(orbit[t] for t in nbr(a) if orbit[t] in free)
        free.remove(x)
        b=min(orbit[t] for t in nbr(x) if orbit[t] in free)
        paths.append((a,x,b))
    assert all(t in V for p in paths for t in p)
    v=Counter(x.bit_count() for x in V)
    c=0
    for i in range(r,n-r+1):
        c=2*v[i]-c
        assert c>=0
    assert c==0
    # Construct directed port maps explicitly.
    ports={x:(x,x) for x in V-set(v for p in paths for v in p)}
    for a,x,b in paths:
        assert x in {orbit[t] for t in nbr(a)} & {orbit[t] for t in nbr(b)}
        assert sizes[a]==sizes[b]==n and bit(a)==bit(b)
        ports[a]=(a,b)
    residual=0
    change=0
    for parity in (0,1):
        src=sorted(b for a,b in ports.values() if bit(b)==parity)
        tgt=sorted(a for a,b in ports.values() if bit(a)!=parity)
        assert len(src)==len(tgt)
        ids={w:i for i,w in enumerate(tgt)}
        triples=[(i,ids[orbit[t]],float(W[min(b.bit_count(),t.bit_count())]))
                 for i,b in enumerate(src) for t in nbr(b) if orbit[t] in ids]
        i,j,w=map(np.asarray,zip(*triples))
        k=len(src)
        P=coo_matrix((w,(i,j)),shape=(k,k)).tocsr()
        R=bmat([[None,P],[P.T,None]],format="csr")
        deg=R@np.ones(2*k)
        rhs=(1-deg)*np.repeat([1,-1],k)
        L=diags(deg)-R
        z=np.r_[spsolve(L[:-1,:-1].tocsc(),rhs[:-1]),0]
        diff=z[i]-z[k+j]
        assert np.isfinite(z).all() and min(1+diff)>0
        change=max(change,max(abs(diff)))
        Q=coo_matrix((w*(1+diff),(i,j)),shape=(k,k))
        residual=max(residual,max(abs(Q@np.ones(k)-1)),max(abs(Q.T@np.ones(k)-1)))
        assert residual<1.e-8
    return len(ports),change,residual
if __name__=='__main__':
    long_tests()
    for n in (11,13,15):
        for r in range(1,n//2+1):
            for mode in (['all','none','pair','mixed'] if n==15 and r<=6 else ['all']):
                N,b,e=band(n,r,mode)
                print(n,r,mode,N,'max correction %.6f'%b,'margins within 1e-8')
