from reps import *
G=set()
for line in open('fast.log'):
 a,b,z,t=map(int,line.split())
 if not t or a.bit_count()!=9: continue
 V=a+(b<<12)
 masks=[k for k in range(24) if not V>>k&1]
 for M in maps:
  G.add((1<<24)-1-sum(1<<M[k] for k in masks))
print('good',len(G))
for line in open('fast.log'):
 a,b,z,t=map(int,line.split())
 if a.bit_count()!=10:continue
 V=a+(b<<12)
 C=[(i,j) for i in bits(a) for j in bits(b) if (V^(1<<i)^(1<<(j+12))) in G]
 print(a,b,len(C), min(sum(i!=k and j!=l for i,j in C) for k in bits(a) for l in bits(b)))
H=set()
for a,b in [(4086,1791),(4092,3807)]:
 V=a+(b<<12)
 masks=[k for k in range(24) if not V>>k&1]
 for M in maps: H.add((1<<24)-1-sum(1<<M[k] for k in masks))
for V in [(4094+(4094<<12)),(4094+(4079<<12))]:
 print('bad links',sum((V^(1<<i)^(1<<(j+12))) in H for i in bits(V&4095) for j in bits(V>>12)))
rows=[list(map(int,line.split())) for line in open('fast.log')]
assert [r[:3] for r in rows]==[list(map(int,line.split())) for line in open('reps')]
assert len(rows)==94
assert all(t for a,b,z,t in rows if a.bit_count()>=10)
assert len(G)==35344
for a,b,z,t in rows:
 V=a+(b<<12)
 if a.bit_count()==10 and V not in H:
  C=[(i,j) for i in bits(a) for j in bits(b) if (V^(1<<i)^(1<<(j+12))) in G]
  assert min(sum(i!=k and j!=l for i,j in C) for k in bits(a) for l in bits(b)) >=34
 if a.bit_count()==11:
  assert sum((V^(1<<i)^(1<<(j+12))) in H for i in bits(a) for j in bits(b))<=9
print('All gluing thresholds verified.')
