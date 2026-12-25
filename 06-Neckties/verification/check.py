"""Direct orbit enumeration and lifting by adjacency in actual binary words."""
from itertools import product, pairwise

if not __debug__:
    raise RuntimeError("Use Python without -O")

def cube(d):
    return [format(i^(i>>1),f'0{d}b') for i in range(1<<d)] if d else ['']

def anti(d):
    if d==1:
        return ['0','1']
    orders=['00 01 11 10','10 00 01 11','11 01 00 10','10 00 01 11']
    return [w+s for i,w in enumerate(anti(d-2))
            for s in orders[i if i<2 else 2+i%2].split()]

def rev(d):
    if d==1:
        return ['0','1']
    p=rev(d-2)
    return (['0'+w+'0' for w in p]+['0'+w+'1' for w in anti(d-2)[::-1]]
            +['1'+w+'1' for w in p])

def fixed(m,f):
    if f>=2:
        p=rev(2*m+1)
        return ['0'+v+w for i,v in enumerate(cube(f-2))
                for w in (p if i%2==0 else p[::-1])]
    if m==0:
        return ['0']
    return (['0'+w+'0' for w in rev(2*m-1)[::-1]]
            +['0'+w[:m-1]+'0'+w[m-1:]+'1' for w in cube(2*m-2)])

def neg(w):
    return w.translate(str.maketrans('01','10'))

def orbit(w,f):
    h=max(f-1,0)
    r=w[:h]+w[h:][::-1]
    return {w,r,neg(w),neg(r)}

def near(a,b,limit=1):
    return 1<=(int(a,2)^int(b,2)).bit_count()<=limit

def rings(m,shift=True):
    D=1<<(m-2)
    N=2*D
    base=anti(m-2) if m%2 else [w+b for i,w in enumerate(anti(m-3)) for b in ('10' if i%2 else '01')]
    limit=1 if m%2 else 2
    u=['0'+w for w in base]
    u+=[neg(w) for w in u]
    w=['0'+v for v in u]
    succ={}
    for b in (0,1):
        for d in range(0,D,2):
            start=-int(shift and b==1 and d>0)
            cut={a%N for a in range(start,start+D)}
            for i in range(N):
                succ[b,i,d]=(b,(i-1)%N,d+1)
                if i in cut:
                    k=i-int(shift and b==1 and d==0)
                    succ[b,i,d+1]=(b,k%(D if d+2==D else N),d+2)
                else:
                    succ[b,i,d+1]=(b,i,d)
        for i in range(D):
            succ[b,i,D]=(1-b,i,0)
    assert set(succ)==set(succ.values())
    cycles=[]
    while succ:
        first=a=next(iter(succ))
        p=[]
        while a in succ:
            b,i,d=a
            right=w[(i+d)%N]
            p.append(w[i]+(neg(right) if b else right)[::-1])
            a=succ.pop(a)
        assert a==first
        cycles.append(p)
    if not shift:
        assert len(cycles)==D
        return
    p,=cycles
    # Find a closed lift by dynamic programming, independently of suffix edits.
    previous=[{p[0]:None}]
    for v in p[1:]:
        options={w:x for w in sorted(orbit(v,0)) for x in previous[-1] if near(w,x,limit)}
        assert options
        previous.append(options)
    last=next(x for x in previous[-1] if near(x,p[0],limit))
    out=[]
    for step in reversed(previous):
        out.append(last)
        last=step[last]
    return out[::-1]

def check(m,f):
    n=2*m+f
    classes={min(orbit(''.join(w),f)) for w in product('01',repeat=n)}
    if f==0 and m%2==0:
        assert sum((-1)**w.count('1') for w in classes)==1<<(m-1)
        p=rings(m) if m>=4 else '0000 0001 0010 0011 0101 0110'.split()
        assert len(p)==len(classes) and {min(orbit(w,f)) for w in p}==classes
        assert all(near(a,b,2) for a,b in pairwise(p+[p[0]]))
        return 'excluded'
    if f:
        p=fixed(m,f)
    elif m==1:
        p=['00','01']
    else:
        rings(m,False)
        p=rings(m)
        assert near(p[0],p[-1])
    assert all(near(a,b) for a,b in pairwise(p))
    assert len(p)==len(classes)
    assert {min(orbit(w,f)) for w in p}==classes
    if f==0 and m>=3:
        print("Closed lift for length",n,"uses",len(p),"words; unshifted control gives",1<<(m-2),"cycles")
        if m==3:
            print("Sample for n=6:",' '.join(p))
        return 'closed'
    if f==1 and m>=1:
        q=2*m-2
        tail=anti(q-1) if q else []
        end=[w+b for i,w in enumerate(tail) for b in ('10' if i%2 and i+1<len(tail) else '01')] if q else ['']
        z=p[:len(p)-len(end)]+['0'+w[:m-1]+'0'+w[m-1:]+'1' for w in end]
        assert len(z)==len(classes) and {min(orbit(w,f)) for w in z}==classes
        assert all(near(a,b,2) for a,b in pairwise(z+[z[0]]))
    return 'path'

if __name__=='__main__':
    counts={'closed':0,'path':0,'excluded':0}
    for n in range(1,20):
        for m in (range(n//2+1) if n<=14 else [n//2]):
            counts[check(m,n-2*m)]+=1
    print("All normal forms through length 14 and literal reversal through 19:",counts)
    print('Cyclic distance at most two checked for reversal, lengths 3 through 19.')
