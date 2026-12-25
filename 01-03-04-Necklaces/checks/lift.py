"""Construct actual Gray representatives. Odd n, b>=2. Python 3.10+, assertions on."""
from binary_base import build
from itertools import product
from functools import lru_cache
from math import gcd
from hashlib import sha256
def rot(x,i):return x[i:]+x[:i]
def step(x,y):return sum(abs(a-b) for a,b in zip(x,y))==1
def rotations(x):return [rot(x,i) for i in range(len(x))]
def align(p):
 out=[p[0]]
 for y in p[1:]:out.append(next(z for z in rotations(y) if step(out[-1],z)))
 return out
def blocks(x,active):
 n=len(x); d=next(i for i in range(1,n+1) if rot(x,i)==x)
 return [list(range(i,n,d)) for i in range(d) if not active or x[i]]
def binary(n):
 if n==1:return [(0,),(1,)]
 W,_,P,_=build(n)
 return align([tuple(map(int,format(W[i],f'0{n}b'))) for i in P])
@lru_cache(None)
def corner(b,h,s,t):
 # flatten simultaneous blocks, each length h, s and t use corner flags
 l=len(s); a=next(i for i in range(l) if s[i]!=t[i])
 assert sum(x!=y for x,y in zip(s,t))%2
 p=neck(b,h)
 if s[a]:p=[tuple(b-1-v for v in z) for z in p]
 if l==1:return p
 assert len(p)%2==0
 ids=[i for i in range(l) if i!=a]; cur=tuple(s[i] for i in ids);out=[]
 for j,x in enumerate(p):
  dest=tuple(t[i] for i in ids) if j+1==len(p) else (1-cur[0],)+cur[1:]
  groups=blocks(x,False);d=len(groups)
  expand=lambda q:tuple(bit for bit in q for _ in range(d))
  sub=corner(b,h//d,expand(cur),expand(dest))
  for y in sub:
   z=[None]*(h*l);z[a*h:a*h+h]=x
   for k,i in enumerate(ids):
    for u,g in enumerate(groups):
     for v,pos in enumerate(g):z[i*h+pos]=y[(k*d+u)*(h//d)+v]
   out.append(tuple(z))
  cur=dest
 return out
def assign(x,y,odd,alphabet):
 # parity targets on left exit / right entry. Enumerate invariant boundary pairs.
 n=len(x); i=next(j for j in range(n) if x[j]!=y[j]); assert step(x,y)
 g=blocks(x,odd); f=blocks(y,odd)
 for bits in product((0,1),repeat=len(g)):
  a=[0]*n
  for u,z in zip(g,bits):
   for k in u:a[k]=1+(alphabet-2)*z if odd else 2*x[k]+z
  b=a.copy();b[i]+=y[i]-x[i]
  if sum(a)%2!=int(not odd):continue
  if odd:
   if b[i]!=(1 if y[i] else 0):continue
  elif b[i]//2!=y[i]:continue
  if all(len({b[k] for k in u})==1 for u in f):return tuple(a),tuple(b)
 raise ValueError((x,y))
@lru_cache(None)
def neck(b,n):
 if b==2:return binary(n)
 odd=b%2; p=neck(2 if odd else b//2,n)
 joins=[assign(x,y,odd,b) for x,y in zip(p,p[1:])]
 out=[]
 for j,x in enumerate(p):
  s=joins[j-1][1] if j else (0,)*n
  t=joins[j][0] if j+1<len(p) else (b-1,)*n
  groups=blocks(x,odd)
  if not groups:
   assert s==t==(0,)*n
   out.append(s);continue
  size=b-1 if odd else 2
  base=[int(z!=0) if odd else 2*z for z in x]
  flags=lambda w:tuple((w[u[0]]-base[u[0]])//(size-1) for u in groups)
  h=len(groups[0])
  for row in corner(size,h,flags(s),flags(t)):
   v=base.copy()
   for k,u in enumerate(groups):
    for i,l in enumerate(u):v[l]+=row[k*h+i]
   out.append(tuple(v))
  assert out[-1]==t
 return out
def check(b,n):
 p=neck(b,n)
 assert p[0]==(0,)*n and p[-1]==(b-1,)*n
 assert all(step(x,y) for x,y in zip(p,p[1:]))
 assert all(0<=z<b for x in p for z in x)
 count=sum(b**gcd(i,n) for i in range(n))//n
 assert len(p)==len({min(rotations(x)) for x in p})==count
 for j,x in enumerate(p):
  if len(set(x))==1:
   if j:assert sum(p[j-1])+1==sum(x)
   if j+1<len(p):assert sum(x)+1==sum(p[j+1])
  if b==2 and 1<sum(x)<n and len(blocks(x,True))==1:
   assert sum(p[j-1])==sum(p[j+1])==sum(x)+1
 print(b,n,len(p),sha256(b''.join(map(bytes,p))).hexdigest(),flush=True)
if __name__=='__main__':
 for n,m in [(1,16),(3,16),(5,10),(7,6),(9,4),(11,3),(13,2),(15,2),(17,2),(19,2),(21,2)]:
  for b in range(2,m+1):
   check(b,n);neck.cache_clear();corner.cache_clear()
