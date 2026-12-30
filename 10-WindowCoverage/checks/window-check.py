from itertools import product
from math import comb

def words(k):
 for p in product("01",repeat=k):
  yield ''.join(p)

def packing(x):
 if '0' not in x:return True
 if x.index('0')%2==0:return False
 parity=0
 while x.endswith('10'):
  x=x[:-2]
  parity^=1
 return x.endswith('00' if parity else '1')
def window(x,k):
 s='0'*k+x+'0'*k
 return set(s[i:i+k] for i in range(len(s)-k+1))

for k in range(2,14):
 n=k+1
 P=set(x for x in words(k) if packing(x))
 assert len(P)*5==2**k+[-1,3,1,2][k%4]
 assert min(w.count('1') for w in P)>=2
 assert all(len(window(x,k)&P)<=1 for x in words(n))
 assert sum((t-2)*comb(n-t+1,2) for t in range(3,n+1))==comb(n,4)
print('packing, cardinality, padding, traversal sum k=2..13 passed')
def F(s,a,b,x):
 maps=[['121','100','000'],['112','200','000']][s]
 def one(u):
  for segment in reversed((u+'0'*b).split('1')):
   yield min(len(segment),2)
 def state(u):
  z=x
  for i in one(u):z=int(maps[i][z])
  return z
 return {state(u) for u in words(a)}
G=[{1},{2},{0,1}]
for a,b in product(range(4), repeat=2):
 for l,r in product(range(3),repeat=2):
  assert F(1,a,b,r)&G[l] or any(r in G[y] for y in F(0,b,a,l))
 print(a,b,' '.join(''.join(map(str,sorted(F(s,a,b,x)))) for s,x in product(range(2),range(3))))
print('all 144 end-state choices passed')
