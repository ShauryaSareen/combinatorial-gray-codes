"""Independent check of the first-moment barrier and small cycle conditioning."""
from itertools import permutations
from fractions import Fraction as F
from math import comb

def p(x,n):
    return F(x,n)**x

def j(x,y,n=12):
    return p(n-x,n)*p(n-y,n)/p(n-x-y,n)

def q(x,t,h):
    return F(t**(2*x)*h**(12-2*x),p(x,12)**2*p(12-2*x,12))

def ratio(t,s,b,x,y):
    a=37-2*t-b*s
    c=38-2*s-t
    coeffA=min(j(x,x)**d * j(x,x,12*t)**(a-d*t) for d in range(1,a//t+1))
    coeffB=min(j(y,y)**u * j(y,y,12*s)**(c-u*s) for u in range(c//s+1))
    return q(x,t,2)*coeffA/t**12*(q(y,s,1)*coeffB*j(x,y)**2/(s-1)**12)**b

arr=[]
for t in range(1,38):
 for s in range(2,38):
  for b in range(1,38):
   if 3*t+b*s>37 or 2*s+t>38:continue
   score=max(ratio(t,s,b,x,y) for x,y in ((2,3),(3,4),(3,2),(3,3)))
   arr.append((score,(t,s,b)))
score,arg=min(arr)
assert len(arr)==433 and arg==(6,6,3) and score>F(7,5)
print(len(arr),arg,float(score))
for m in range(3,9):
 for l in range(1,(m-1)//2+1):
  ct=single=0
  for perm in permutations(range(m)):
   if set(perm[:l]).intersection(range(l,2*l)):continue
   ct+=1
   v=perm[0];steps=1
   while v!=0:v=perm[v];steps+=1
   if steps==m:single+=1
  assert F(single,ct)==F(m-2*l,(m-l)**2)
print('Cycle conditioning verified through m=8')
