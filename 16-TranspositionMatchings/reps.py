from c import *
W=A+B
idx={w:k for k,w in enumerate(W)}
def inv(p):return tuple(p.index(i) for i in range(4))
def coll(x,y):return tuple(x[y[i]] for i in range(4))
def alter(p,x,y,b):return idx[coll(x,coll(inv(p) if b else p,y))]
maps=list(set(tuple(alter(p,x,y,b) for p in W) for x in W for y in W for b in [0,1]))
print(len(maps))
with open('reps','w') as f:
 for d in range(4):
  masks=set(tuple(a)+tuple(b) for a in combinations(range(12),d) for b in combinations(range(12,24),d))
  while masks:
   z=min(masks)
   orb={tuple(sorted(M[j] for j in z)) for M in maps}
   assert orb<=masks
   masks-=orb
   g=2**24-1-sum(2**k for k in z)
   print(g%4096,g//4096,len(orb),file=f)
open('edges.h','w').write('int E[12]={' + ','.join(map(str,E))+'};\nint F[12]={' + ','.join(map(str,F))+'};\n')
