"""Independent audit of the direct construction (worker 6). Shares no code with direct.py/star.py.
Everything is checked on real permutations of n letters: the quotient is computed as orbits of f,
not from formulas; the final cycle is lifted step by step and tested for spanning, simplicity,
adjacency, closure, balance, invariance. x, the Hamilton cycle of X, F-split and layer paths are randomised."""
import sys, random, itertools
from math import factorial
from collections import Counter
sys.setrecursionlimit(10**6)
def par(p):
    p=list(p); s=0; idx={v:i for i,v in enumerate(sorted(p))}; p=[idx[v] for v in p]
    seen=[0]*len(p)
    for i in range(len(p)):
        c=0
        while not seen[i]: seen[i]=1; i=p[i]; c+=1
        if c: s+=c-1
    return s%2
def swap(v,i,j): v=list(v); v[i],v[j]=v[j],v[i]; return tuple(v)
# ---- laceability, own recursion: free positions pos (pos[0] = centre), all others frozen
def base(a,b,pos):
    tgt=24; path=[a]; seen={a}
    def go(v):
        if len(path)==tgt: return v==b
        L=[swap(v,pos[0],p) for p in pos[1:]]; random.shuffle(L)
        for w in L:
            if w in seen or (w==b and len(path)!=tgt-1): continue
            seen.add(w); path.append(w)
            if go(w): return True
            seen.discard(w); path.pop()
        return False
    assert go(a),(a,b); return path
def ham(a,b,pos):
    assert par(a)!=par(b) and all(a[i]==b[i] for i in range(len(a)) if i not in pos)
    if len(pos)==4: return base(a,b,pos)
    leaf=random.choice([p for p in pos[1:] if a[p]!=b[p]]); rest=[p for p in pos if p!=leaf]
    mid=[a[p] for p in pos if a[p] not in(a[leaf],b[leaf])]; random.shuffle(mid)
    order=[a[leaf]]+mid+[b[leaf]]; out=[]; cur=a
    for c,d in zip(order,order[1:]):
        # exit: leaf=c, centre=d, parity opposite to entry
        others=[a[p] for p in pos if a[p] not in(c,d)]; random.shuffle(others)
        ex=list(a); ex[leaf]=c; ex[pos[0]]=d
        free=[p for p in rest if p!=pos[0]]
        for p,l in zip(free,others): ex[p]=l
        ex=tuple(ex)
        if par(ex)==par(cur): ex=swap(ex,free[0],free[1])
        out+=ham(cur,ex,rest); cur=swap(ex,pos[0],leaf)
    return out+ham(cur,b,rest)
def audit(n,t,seed,qwant=None):
    """letters 0..n-1; N=0, M=1, paper letter i = i+1. slot 0 centre, leaf j = slot j+1, leaves Z/m."""
    random.seed(seed); m=n-1; k=n-2; N,M=0,1
    assert t[0]==0 and t[1]==1
    def f(v): return (t[v[0]],)+tuple(t[v[1+(j-1)%m]] for j in range(m))
    def norm(v):                      # canonical element of the f-orbit and orbit
        o=[v]
        while True:
            w=f(o[-1])
            if w==v: break
            o.append(w)
        assert len(o)==m; return min(o)
    # small arrangement a=(slot*,1..k) -> big permutation with N on leaf 0
    big=lambda a:(a[0],N)+tuple(a[1:])
    g=lambda a:tuple(t[a[i-1]] for i in range(m))   # index -1 = last
    A=lambda u:(M,)+u
    D=lambda j,u:swap(A(u),0,j)
    B=lambda u:g(A(u)); C=lambda u:D(k,u)
    H=lambda u:(N,)+A(u)                            # N centre, m-tuple on leaves 0..k
    letters=list(range(2,n)); X=set(itertools.permutations(letters))
    allx=list(X)
    while True:
        x=random.choice(allx); w=swap(B(x),0,1)[1:]
        assert D(1,w)==B(x)
        if sum(p!=q for p,q in zip(x,w))>=3: break
    assert par(x)!=par(w)
    # Hamilton cycle of X, centre = last index
    pos=[k-1]+list(range(k-1))
    for _ in range(400):
        cyc=ham(x,swap(x,k-1,random.randrange(k-1)),pos); i=cyc.index(w)
        if qwant is None or qwant in(len(cyc)-1-i,i-1): break
    L=len(cyc); assert L==factorial(k) and set(cyc)==X
    if i-1<L-1-i: cyc=[cyc[0]]+cyc[:0:-1]; i=L-i
    q=L-1-i; assert i%2==1 and q>=2 and q%2==0
    if q>=4: xp,e,F,S=cyc[1],cyc[i-1],cyc[i+1:],cyc[2:i-1]
    else: xp,e,F,S=cyc[-1],cyc[i+1],cyc[i-1:i-5:-1],cyc[i-5:0:-1]
    assert sorted([x,xp,w,e]+F+S)==sorted(X) and len(F)>=4 and len(F)%2==0
    assert len(S)%2==0 and len(S)>=6*(k-3) and par(S[0])==par(x)==par(F[0])
    O=big
    def T(l):
        r=[]; l=list(l)
        while len(l)>4:
            a,b,c=l[:3]; r+=[O(A(a)),H(a),O(B(a)),O(B(b)),H(b),O(A(b)),O(C(b)),O(C(c))]; l=l[2:]
        a,b,c,d=l
        return r+[O(A(a)),H(a),O(B(a)),O(B(b)),H(b),O(A(b)),O(C(b)),O(C(c)),O(C(d)),O(A(d)),H(d),O(B(d)),O(B(c)),H(c),O(A(c))]
    out=[O(B(x)),O(A(w)),H(w),O(B(w)),O(B(e)),H(e),O(A(e)),O(C(e)),O(C(w)),O(C(F[0]))]+T(F); last=F[-2]
    # random even split of S into k-3 pieces of length >=6
    ex=(len(S)-6*(k-3))//2; cuts=[0]*(k-3)
    for _ in range(ex): cuts[random.randrange(k-3)]+=2
    p=0
    for j,extra in zip(range(3,k),cuts):
        G=S[p:p+6+extra]; p+=len(G)
        a,b,c=G[:3]
        out+=[O(v) for v in ham(D(j,last),D(j,b),[s for s in range(m) if s!=j])]
        out+=[O(A(b)),H(b),O(B(b)),O(B(a)),H(a),O(A(a)),O(C(a)),O(C(b)),O(C(c))]+T(G[2:]); last=G[-2]
    assert p==len(S)
    g2=g(g(A(x)))
    out+=[O(v) for v in ham(D(2,last),g2,[s for s in range(m) if s!=2])]
    out+=[H(x),O(A(x)),O(C(x)),O(C(xp)),O(A(xp)),H(xp),O(B(xp))]
    # ---- quotient check from scratch
    keys=[norm(v) for v in out]
    assert len(keys)==len(set(keys))==factorial(n)//m
    # ---- lift
    v=out[0]; cur=v; cols=[]; verts=[v]
    for key in (keys[1:]+keys[:1])*1:
        nb=[(j,swap(cur,0,j+1)) for j in range(m)]
        hit=[(j,z) for j,z in nb if norm(z)==key]; assert len(hit)==1,(len(hit))
        cols.append(hit[0][0]); cur=hit[0][1]; verts.append(cur)
    s=0; y=v
    while y!=cur: y=f(y); s+=1; assert s<m
    # translate
    verts.pop(); full=[]; colors=[]; base_=verts
    fs=lambda z:[z:=f(z) for _ in range(s)][-1]
    for r in range(m):
        full+=base_; colors+=[(c+r*s)%m for c in cols]; base_=[fs(z) for z in base_]
    assert len(set(full))==len(full)==factorial(n)
    for a,b,c in zip(full,full[1:]+full[:1],colors): assert swap(a,0,c+1)==b
    cnt=Counter(colors); assert set(cnt.values())=={n*factorial(n-2)} and len(cnt)==m
    where={z:i for i,z in enumerate(full)}; sh={(where[f(z)]-i)%len(full) for i,z in enumerate(full)}
    assert len(sh)==1
    return s,q
def ord_ok(t,m):
    r=tuple(range(len(t)))
    for _ in range(m): r=tuple(t[a] for a in r)
    return r==tuple(range(len(t)))
if __name__=='__main__':
    n=int(sys.argv[1]); reps=int(sys.argv[2]); lim=int(sys.argv[3]) if len(sys.argv)>3 else 10**9
    ts=[(0,1)+p for p in itertools.permutations(range(2,n))]
    ts=[t for t in ts if par(t)==n%2 and ord_ok(t,n-1)]
    random.seed(n); random.shuffle(ts); res=Counter(); qs=Counter(); nt=0
    for t in ts[:lim]:
        nt+=1
        for r in range(reps):
            s,q=audit(n,t,1000*r+7,2 if r%3==0 and n<=7 else None); res[s]+=1; qs[min(q,8)]+=1
    print('n',n,'admissible twists',len(ts),'tested',nt,'runs',sum(res.values()),'shifts',dict(res),'short arc q (8 = 8 or more)',dict(sorted(qs.items())))
