"""Direct construction and exhaustive verification of selected threshold cycles.
Check literal representatives, preserving the input rotation at the closing edge.
No Lean imports. Third-band input uses the integer witnesses in the supplement."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import json,re,sys
from lift import blocks,neck,align,rot,rotations,step
from pivots import pivot_cycle

@lru_cache(None)
def mixed(sizes,h,s,t):
    """Simultaneous rotation of blocks with distinct even alphabet sizes."""
    assert all(a>=2 and a%2==0 for a in sizes)
    assert sum(x!=y for x,y in zip(s,t))%2
    i=next(j for j in range(len(s)) if s[j]!=t[j])
    path=neck(sizes[i],h)
    if s[i]:path=path[::-1]
    if len(sizes)==1:return path
    ids=[u for u in range(len(s)) if i!=u]
    cur=tuple(s[u] for u in ids); out=[]
    for j,x in enumerate(path):
        end=tuple(t[u] for u in ids) if j+1==len(path) else (1-cur[0],)+cur[1:]
        subgroups=blocks(x,False)
        d=len(subgroups)
        def expand(z):return tuple(k for k in z for _ in range(d))
        F=mixed(expand([sizes[u] for u in ids]),h//d,expand(cur),expand(end))
        for y in F:
            row=[None]*(len(sizes)*h)
            row[i*h:i*h+h]=x
            for a,u in enumerate(ids):
                for e,g in enumerate(subgroups):
                    for f,v in enumerate(g):row[u*h+v]=y[a*h+e*(h//d)+f]
            out.append(tuple(row))
        cur=end
    return out

def gate(p,q,x,y):
    assert step(x,y)
    i=next(j for j in range(len(x)) if x[j]!=y[j])
    G=blocks(x,False); H=blocks(y,False)
    for bits in product([0,1],repeat=len(G)):
        a=[None]*len(x)
        for g,k in zip(G,bits):
            for j in g:a[j]=p+1+k*q if x[j] else k*p
        if sum(a)%2 or a[i]!=p+x[i]:continue
        b=a.copy();b[i]=p+y[i]
        if all(len({b[j] for j in g})==1 for g in H):
            return tuple(a),tuple(b)
    raise ValueError((x,y))

def cycle(n,r,p,q,words):
    seq=align([tuple(map(int,format(u,f'0{n}b'))) for u in words])
    a=next(k for k in range(n) if step(seq[-1],rot(seq[0],k)))
    links=[gate(p,q,x,y) for x,y in zip(seq,seq[1:]+[rot(seq[0],a)])]
    out=[]
    for i,x in enumerate(seq):
        s,t=links[i-1][1],links[i][0]
        if i==0:s=rot(s,(-a)%n)
        groups=blocks(x,p==0)
        base=[(p+1)*v for v in x]
        sizes=tuple(q+1 if x[g[0]] else p+1 for g in groups)
        def flags(w):return tuple(int(w[g[0]]!=base[g[0]]) for g in groups)
        h=len(groups[0])
        start=len(out)
        for row in mixed(sizes,h,flags(s),flags(t)):
            z=base.copy()
            for j,g in enumerate(groups):
                for k,v in enumerate(g):z[v]+=row[j*h+k]
            out.append(tuple(z))
        assert out[start]==s and out[-1]==t
    assert all(step(v,w) for v,w in zip(out,out[1:]+[rot(out[0],a)]))
    keys={min(rotations(w)) for w in out}
    assert len(keys)==len(out)
    target={min(rotations(w)) for w in product(range(p+q+2),repeat=n) if r<=sum(j>p for j in w)<=n-r}
    assert keys==target
    print('n r p q',n,r,p,q,'classes',len(out),'closing shift',a,flush=True)
if __name__=='__main__':
    src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'proof'
    for n in (5,7,9):
        for r in range(1,min(3,n//2)+1):
            if n==5:words=[1,3,7,15,11,5] if r==1 else [3,7,5,11]
            elif r<3:words=pivot_cycle(n,r)
            else:
                s=(src/f'Fine{n}Data.lean').read_text()
                words=sum([json.loads(x) for x in re.findall(r'^def s\d+ : List Nat := (\[.*\])',s,re.M)],[])
            for p,q in [(0,1),(1,1),(0,3),(1,3),(3,1)]:
                if (p+q+2)**n<=300000:cycle(n,r,p,q,words)
