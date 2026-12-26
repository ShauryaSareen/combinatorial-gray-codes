"""Checks every finite claim printed in the manuscript (own code, standard library only)."""
from itertools import permutations
from collections import Counter
from math import factorial
def sw(v,i): v=list(v); v[0],v[i]=v[i],v[0]; return tuple(v)
# 1. Table of Lemma 2: Hamilton paths of S_4 from 0123, one end per class of odd permutation
W={'0132':'12121312123212123212123','1023':'21231212132121231212132','1230':'12121313121213123121312'}
for end,w in W.items():
    v=(0,1,2,3); seen=[v]
    for c in w: v=sw(v,int(c)); seen.append(v)
    assert len(set(seen))==24==len(seen) and ''.join(map(str,v))==end
odd=[p for p in permutations(range(4)) if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2]
cl=set()
for end in W:
    e=tuple(map(int,end))
    for q in permutations((1,2,3)):          # relabel leaves and letters together, 0123 stays fixed
        b=(0,)+q; r=[0]*4
        for i in range(4): r[b[i]]=b[e[i]]
        cl.add(tuple(r))
assert sorted(cl)==sorted(odd); print('Lemma 2 table: 3 words valid, classes cover all',len(odd),'odd ends')
# 2. n=4: all rooted oriented Hamilton cycles
res=Counter()
def go(v,seen,c):
    for i in (1,2,3):
        w=sw(v,i); d=c[:]; d[i-1]+=1
        if w==(0,1,2,3) and len(seen)==24: res[tuple(sorted(d))]+=1
        elif w not in seen: go(w,seen|{w},d)
go((0,1,2,3),frozenset([(0,1,2,3)]),[0,0,0]); print('n=4:',dict(res)); assert res=={(4,10,10):36}
# 3. certificates for n=5,6
C={5:(1,'141323132434123424123231242434')}
C[6]=(3,'353232341242124125425131454541352342431312521451'+'312145215213424324542145314345323141434543213435'+'134351213131235343453432414145234152534145141342')
for n,(s,w) in C.items():
    m=n-1; cols=[1+(int(c)-1+j*s)%m for j in range(m) for c in w]
    v=tuple(range(n)); L=[]
    for c in cols: L.append(v); v=sw(v,c)
    ok=v==L[0] and len(set(L))==len(L)==factorial(n) and set(Counter(cols).values())=={n*factorial(n-2)}
    B=len(w); rot=lambda x:(x[0],)+tuple(x[1+(i-s)%m] for i in range(m))
    t={a:b for a,b in zip(rot(L[0]),L[B])}
    inv=all(tuple(t[a] for a in rot(L[i]))==L[(i+B)%len(L)] for i in range(len(L)))
    print('n',n,'block',B,'cycle',ok,'letter map',t,'invariant',inv); assert ok and inv
assert all(factorial(k)>=12*k-24 for k in range(4,60)); print('k! >= 12k-24 ok')
