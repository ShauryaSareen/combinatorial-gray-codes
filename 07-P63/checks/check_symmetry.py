"""Reconstruct the generator of the small block certificates independently."""
from collections import Counter
from star import cert
for n,(digits,s) in cert.items():
    m=n-1
    def shift(v):return v[:1]+v[1:][-s:]+v[1:][:-s]
    v=list(range(n))
    order=[]
    counts=Counter()
    for j in range(m):
        for c in digits:
            order.append(tuple(v))
            i=(int(c)-1+s*j)%m+1
            counts[i]+=1
            v[i],v[0]=v[0],v[i]
    block=len(digits)
    rename=dict(zip(shift(order[0]),order[block]))
    def action(v):return tuple(rename[x] for x in shift(v))
    assert all(action(v)==order[(i+block)%len(order)] for i,v in enumerate(order))
    assert len(set(order))==len(order) and tuple(v)==order[0]
    assert all(counts[i]==block for i in range(1,n))
    print(n,'shift',s,'letter images',tuple(rename[i] for i in range(n)),'verified on',len(order),'vertices')
