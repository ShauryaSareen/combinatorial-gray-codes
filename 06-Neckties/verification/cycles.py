"""Construct the odd and fixed-coordinate cycles and test raw representatives.
Also solve tiny instances by independent exhaustive search on actual words."""
from itertools import product, pairwise
from check import anti, cube, rev, neg, orbit, near, rings, fixed
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def turned(q):
    if q == 3:
        return '000 010 011 111 101 001'.split()
    return (['0'+w+'0' for w in rev(q-2)]
          + ['0'+w+'1' for w in reversed(anti(q-2))]
          + ['1'+w+'1' for w in turned(q-2)])

def odd_cycle(m):
    q=2*m-1
    a=turned(q)
    lo=['0'+w+'0' for w in a[::-1]]
    hi=[]
    for i,s in enumerate(anti(q-2)):
        for b in ('10' if i%2 else '01'):
            w=s[:m-2]+b+'0'+s[m-2:]
            hi.append('0'+w+'1')
    assert hi[-1][1:-1]==a[-1]
    return lo+hi

def extend_path(p,flip):
    out=[]
    for i,s in enumerate(p):
        for uv in ('10' if i%2 else '01'):
            out.append(('1' if flip else '0')+s+(neg(uv) if flip else uv))
    for i,order in enumerate((reversed(p),p)):
        for s in order:
            out.append(("0" if flip else "1")+s+str(i^int(flip)))
    return out

def split(q):
    if q==3:
        return '000 010 110 100 101 111'.split(),['001','011']
    a,b=split(q-2)
    return extend_path(a,False),extend_path(b,True)

def ordinary(q):
    if q==3:
        return turned(3)
    a=turned(q-2)
    u,v=split(q-2)
    assert (u[0],u[-1],v[0],v[-1])==(a[0],'1'*(q-2),a[-1],neg(a[-1][::-1]))
    p=(['0'+s+'0' for s in reversed(a)]
     + ['0'+s+'1' for s in u]
     + ['1'+neg(s[::-1])+'1' for s in a]
     + ['0'+s+'1' for s in reversed(v)])
    assert all(w<=w[::-1] for w in p)
    return p

def new(m,f):
    if f==0:
        return rings(m)
    if f==1:
        return odd_cycle(m)
    if f==2:
        return ['0'+w for w in ordinary(2*m+1)]
    return fixed(m,f)

def brute(n,f):
    # Every possible word of the starting class is tried. No prescribed orientation.
    words=list(map(''.join,product('01',repeat=n)))
    rep={w:min(orbit(w,f)) for w in words}
    labels=set(rep.values())
    neighbours={w:[x for x in words if near(x,w)] for w in words}
    def solve(closed):
        if closed and len(labels)<3:
            return False
        def visit(x,u,rest):
            if not rest:
                return not closed or near(x,u)
            return any(visit(w,u,rest-{rep[w]}) for w in neighbours[x] if rep[w] in rest)
        return any(visit(w,w,labels-{rep[w]}) for w in words)
    return solve(False),solve(True)

if __name__=='__main__':
    cnt=0
    for n in range(1,20):
        for m in range(n//2+1):
            f=n-2*m
            path=bool(f or m%2)
            cyc=path and n>=3 and (n!=3 or m==0)
            if n<=4:
                found=brute(n,f)
                print(f'n={n}, m={m}, f={f}, exact path and cycle: {found}')
                assert found==(path,cyc)
            if not cyc or (n>15 and f>2):
                continue
            s=new(m,f)
            assert all(near(x,y) for x,y in pairwise(s+[s[0]]))
            assert all(len(w)==n for w in s)
            labels={min(orbit(w,f)) for w in s}
            # Rather than trusting the formula, enumerate all words independently.
            assert len(s)==len(labels)
            assert labels=={min(orbit(''.join(w),f)) for w in product('01',repeat=n)}
            if n==5 and f==1:
                print('Five-bit literal cycle:',*s)
            cnt+=1
    print('Verified',cnt,'one-bit cycles. All positive cyclic cases through 15, plus f<=2 through 19.')
