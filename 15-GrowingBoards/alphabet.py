from itertools import product
from collections import Counter
from math import ceil
for a in range(2,11):
 k=5;b=2;q=2;N=q*k
 C=[Counter() for _ in range(N)]
 for v in product(range(a),repeat=k):
  w=list(v)
  for i in range(N+b):w.append((w[i]+w[i+1])%a)
  for d in range(1,N+1):C[d-1][(v[0]-w[d])%a,(v[1]-w[d+1])%a]+=1
 assert all(len(c)==a**b and set(c.values())=={a**(k-b)} for c in C)
 print('uniform difference',a,k,b,N)
for a in range(2,6):
 for k in range(2,6):
  for B in range(k,2*k):
   # Boards with k sites on either side of the edited position, shared central cell
   # Only zero vs nonzero matters here.
   for z in product((0,1),repeat=2*k-1):
    if sum(z)>B:continue
    e=1
    starts=[i for i in range(k) if all(a*sum(z[i+k-d:i+k])>=(a-1)*d-a*e for d in range(1,k+1))]
    if starts:assert (a-1)*(k+max(starts)-min(starts))<=a*(B+2*e)
print('support span PASS')
