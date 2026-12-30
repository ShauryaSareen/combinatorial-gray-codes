"""Enumerate the boards in the upper bound and check every padded target."""
from itertools import product
from math import comb

def words(n):
    return map(''.join, product('01',repeat=n))

def state(x, maps):
    gaps=x.split('1')[1:-1]
    s=0
    for g in reversed(gaps):
        s=maps[min(2,len(g))][s]
    return s

def stop(x):
    ends=[x.index(t)+len(t) for t in ('100','1011') if t in x]
    return min(ends,default=len(x)+1)

def check(k):
    n=k+1
    seen={'0'*k}
    paired=other=exceptional=0
    for u in words(n-2):
        x='1'+u+'1'
        if '0' not in x: continue
        left=state(x,((1,2,1),(1,0,0),(0,0,0)))
        right=state(x[::-1],((1,1,2),(2,0,0),(0,0,0)))
        if right not in ({1},{2},{0,1})[left]: continue
        if stop(x)+stop(x[::-1])<=n: paired+=1
        else: other+=1
        padded='0'*(k-1)+x+'0'*(k-1)
        seen.update(padded[i:i+k] for i in range(len(padded)-k+1))
    for y in words(k):
        v=y.strip('0')
        if v and max(stop(v),stop(v[::-1]))>len(v):
            exceptional+=1
            seen.add(y)
    assert 5*paired<=2**k
    assert other<=2*n+comb(n-1,3)
    assert exceptional<=2*comb(k+2,3)
    assert len(seen)==2**k
    print(k,paired,other,exceptional,len(seen))

if __name__=='__main__':
    assert __debug__
    print('k paired other exceptional covered')
    for k in range(2,17): check(k)
