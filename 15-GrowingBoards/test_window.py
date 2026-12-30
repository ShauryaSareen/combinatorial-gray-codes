import random,itertools,math
from functools import reduce
from operator import xor
# Each row is a mask defining one bit of the recurrence.
def rows(k,N):
 a=[1<<i for i in range(k)]
 for i in range(N):a.append(a[i]^a[i+1])
 return a
def rank(a):
 p={}
 for x in a:
  while x:
   i=x.bit_length()
   if i not in p:p[i]=x;break
   x^=p[i]
 return len(p)
def simulate(k,L,q,b):
 T=q*L;R=rows(k,T+L+b)
 U=[reduce(int.__or__,R[t:t+b]) for t in range(T+1)]
 candidates=list(range(0,T+1,L))
 ban=reduce(int.__or__,(U[t] for t in candidates))
 available=[i for i in range(L,k) if not (ban>>i)&1]
 # On tiny examples the eligible set may be empty.
 F=available[:2];M=sum(1<<i for i in F)
 unaffected=[t for t in range(T+1) if not U[t]&M]
 P=list(range(1<<b));random.Random(k*101+L).shuffle(P)
 starts=set();targets=set()
 def state(v):return tuple((v&z).bit_count()%2 for z in R)
 for x in range(1<<k):
  a=state(x)
  hashes=[P[sum(a[t+i]<<i for i in range(b))] for t in unaffected]
  if min(unaffected,key=dict(zip(unaffected,hashes)).get)%L==0:starts.add(x)
 assert all((x^(1<<f)) in starts for x in starts for f in F)
 for x in starts:
  a=state(x)
  for j in range(L):targets.add(a[j:j+k])
 assert len(targets)==1<<k
 for x in starts:
  if x&M:continue
  prev=None
  for j in range(1<<len(F)):
   g=j^(j>>1);y=x|sum(1<<f for i,f in enumerate(F) if g>>i&1)
   board=state(y)[:k+L-1]
   if prev:assert sum(u!=v for u,v in zip(prev,board))==1
   prev=board
 return bool(F)
cnt=free=0
for k in range(4,13):
 for L in range(1,k+1):
  for q in (1,2,3):
   free+=simulate(k,L,q,2);cnt+=1
print('exhaustive small runs, with free bits',cnt,free,flush=True)
for k in (64,97,128,233,521,1024):
 b=k//5;q=math.isqrt(k);a=rows(k,k*q+b)
 for d in range(1,k*q+1):
  assert rank([a[i]^a[i+d] for i in range(b)])==b
 print('all lag ranks',k,b,k*q)
for k in [10**j for j in range(5,13)]:
 q=int(math.sqrt(k/math.log(k)));b=math.ceil(10*math.log2(k));D0=math.ceil(20*math.sqrt(k*math.log(k)))
 for L in {1,k-D0,k//2,k//3,k//q, k//q+1,k//2+1,k//2-1}:
  if L<=0:continue
  D=k-L;w=b+q+2
  # Union bound by unwrapped periods, no expansion of the masks.
  if q*L>=k/2:assert 3*(q*D/k+2)*w+b<D
  else:assert k-max(L,q*L+b)>b
 print('spacing',k,q,D0)
