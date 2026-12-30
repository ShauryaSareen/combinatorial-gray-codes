"""Complementary check of orbit closure and available deletions, CPython 3.10+."""
from itertools import permutations
from math import comb
def sign(w):
    return sum(x>y for i,x in enumerate(w) for y in w[i+1:])%2
W=sorted(permutations(range(4)),key=sign)
idx={w:i for i,w in enumerate(W)}
def swap(w,k):
    x=list(w)
    x[k],x[k+1]=x[k+1],x[k]
    return tuple(x)
def inverse(w):return tuple(w.index(i) for i in range(4))
M=[[idx[swap(w,k)] for w in W] for k in range(3)]+[[idx[inverse(w)] for w in W]]
def orbit(seed):
    reached=set(seed)
    Q=list(reached)
    for S in Q:
        for g in M:
            T=tuple(sorted(g[j] for j in S))
            if T not in reached:reached.add(T);Q.append(T)
    return reached
def deleted(m):
    return tuple(j for j in range(24) if not (m>>j)&1)
cert=list(map(int,open('star-induction.txt')))
assert len(cert)==1915
covered=orbit([deleted(m) for m in cert if m.bit_count()>=18])
for S in covered:assert sum(i<12 for i in S)*2==len(S)
for d in range(4):
    n=sum(len(S)==2*d for S in covered)
    print('loss',d,'verified',n,'total',comb(12,d)**2)
    if d<3:assert n==comb(12,d)**2
bad=orbit([deleted(4092+4096*3807),deleted(4086+4096*1791)])
def choices(S,target):
    for a in range(12):
        if a in S:continue
        for b in range(12,24):
            if b not in S and tuple(sorted((*S,a,b))) in target:yield a,b
worst=max(len(list(choices(S,bad))) for S in covered if len(S)==2)
print('worst forbidden second choice count',worst)
assert worst<=9
least=100
for S in covered-bad:
    if len(S)!=4:continue
    C=set(choices(S,covered));L=[0]*24
    for a,b in C:L[a]+=1;L[b]+=1
    for a in range(12):
        for b in range(12,24):
            least=min(least,len(C)-L[a]-L[b]+int((a,b) in C))
print('least usable third choice count',least)
assert least>=34
def table(a,b):
    S=deleted(a+b*4096)
    C=set(choices(S,covered))
    return min(sum(i!=r and j!=c for i,j in C) for r in range(12) for c in range(12,24))
for a,b,v in [(4092,4092,80),(4092,4086,73),(4092,4078,70),(4092,4062,54),
              (4092,3838,71),(4092,4071,42),(4092,4055,34),(4092,3831,37),
              (4092,2039,61),(4086,4086,81),(4086,3838,53),(4086,4061,77)]:
    assert table(a,b)==v
for a,b,v in [(4094,4094,0),(4094,4079,9)]:
    assert len(list(choices(deleted(a+b*4096),bad)))==v
print('all table entries agree')
from itertools import combinations
for d in range(4):
    remain={A+B for A in combinations(range(12),d) for B in combinations(range(12,24),d)}
    n=0
    while remain:
        O=orbit([next(iter(remain))]);assert O<=remain
        remain-=O;n+=1
    assert n==[1,2,14,77][d]
print('orbit counts agree')
