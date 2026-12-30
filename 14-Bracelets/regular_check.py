from collections import Counter
from itertools import combinations
from math import comb

def group(n,d=None,e=None):
 # cyclic, or C_m by C2 with b a b^{-1}=a^d, b^2=a^e
 if d=='xor': return lambda x,y:x^y
 if d is None:return lambda x,y:(x+y)%n
 m=n//2
 return lambda x,y:(x%m+(d if x>=m else 1)*(y%m)+e*(x>=m)*(y>=m))%m+((x//m+y//m)%2)*m

def orbit_table(n,f):
 q=(1<<n)-1
 assert all(f(f(i,j),k)==f(i,f(j,k)) for i in range(n) for j in range(n) for k in range(n))
 table={}
 for s in range(q+1):
  if s in table:continue
  for x in range(n):
   t=sum(1<<f(x,i) for i in range(n) if (s>>i)&1)
   table[t]=table[t^q]=s
 return table
def solve(n,f):
 T=orbit_table(n,f)
 # use <= floor(n/2) representatives where possible
 q=(1<<n)-1
 def neigh(x):
  return [y for y in range(q+1) if 1<=(x^y).bit_count()<=2 and y.bit_count()<=n//2]
 A=[neigh(x) for x in range(q+1)]
 def dfs(p,S):
  if not S:
   if p[-1].bit_count()<=2:return p
   return
  for y in sorted((z for z in A[p[-1]] if T[z] in S),key=lambda z:sum(T[u] in S for u in A[z])):
   v=dfs(p+[y],S-{T[y]})
   if v:return v
 p=dfs([0],set(T.values())-{0})
 assert set(map(T.get,p))==set(T.values()) and len(set(T.values()))==len(p)
 assert all(1<=(u^v).bit_count()<=2 for u,v in zip(p,p[1:]+p[:1])) or len(p)==1
 return ' '.join('%02x'%x for x in p)
def small():
 for n in range(1,9):
  args=[()]
  if n in (4,8):args += [('xor',)]
  if n==6:args += [(-1,0)]
  if n==8:args += [(1,0),(-1,0),(-1,2)]
  for a in args: print(n,a,solve(n,group(n,*a)))
if __name__=='__main__':small()
