from itertools import combinations
def test(n,dihedral):
 allwords=range(2**n)
 mask=2**n-1
 def canon(x):
  z=int(f'{x:0{n}b}'[::-1],2)
  return min(((y<<i)|(y>>(n-i)))&mask for y in ((x,z,x^mask,z^mask) if dihedral else (x,x^mask)) for i in range(n))
 V={canon(x) for x in allwords}
 W={v:{canon(v^(1<<i)^(1<<j)) for i in range(n) for j in range(i)}|{canon(v^(1<<i)) for i in range(n)} for v in V}
 def path(p,S,t):
  if not S:return p if p[-1]==t else None
  for z in sorted(W[p[-1]]&S,key=lambda z:len(W[z]&S)):
   if z==t and len(S)>1:continue
   r=path(p+[z],S-{z},t)
   if r:return r
 missing=[]
 for s,t in combinations(sorted(V),2):
  r=path([s],V-{s},t)
  if not r:missing.append((s,t));continue
  assert set(r)==V and len(r)==len(V) and all(v in W[u] for u,v in zip(r,r[1:]))
  print('D' if dihedral else 'C',n,s,t,':',' '.join(str(z) for z in r))
 assert missing==[]
 print('missing',n,dihedral,missing)
for i in range(2,9):
 for b in [False,True]: test(i,b)
