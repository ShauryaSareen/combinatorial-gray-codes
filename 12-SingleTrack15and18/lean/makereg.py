"""Generate a Beneš network transporting binary index columns to track rows.
Run from this directory with Python 3.11+ and numpy."""
import numpy as np
from pathlib import Path
import sys
def net(perm,n):
 N=1<<n
 steps=[np.zeros(N,dtype=np.uint8)for _ in range(2*n-1)]
 def rec(p,k,l):
  m=len(p)
  if m==2:
   steps[k][l]=p[0]
   return
  inv=[0]*m
  for i,x in enumerate(p):inv[x]=i
  color=[-1]*m
  for i in range(m):
   if color[i]!=-1:continue
   j=i
   while color[j]==-1:
    color[j]=0;color[j^1]=1
    j=inv[p[j^1]^1]
  left=[];right=[]
  for i in range(0,m,2):
   steps[k][(i<<k)+l]=color[i]
   steps[-1-k][(i<<k)+l]=color[inv[i]]
   left.append(p[i+color[i]]>>1);right.append(p[i+1-color[i]]>>1)
  rec(left,k+1,l);rec(right,k+1,l+(1<<k))
 rec(perm,0,0)
 return [(1<<min(i,2*n-2-i),int.from_bytes(np.packbits(x,bitorder='little'),'little')) for i,x in enumerate(steps)]
def generate(n):
 h,b=Path(f'../data/track{n}.txt').read_text().splitlines()
 P=len(b);N=1<<n;H=[j*(2182 if n==15 else 7279) for j in range(n)]
 f=int(b[::-1],2)
 v=np.frombuffer(b.encode(),dtype=np.uint8).astype(np.int32)-48
 p=sum(np.roll(v,-a)<<i for i,a in enumerate(H)).tolist()
 p+=sorted(set(range(N))-set(p))
 assert len(p)==N
 L=net(p,n)
 data=[]
 for i,a in enumerate(H):
  k=1<<i
  x=(((1<<N)-1)//((1<<k)+1))<<k
  y=x
  for d,m in L[::-1]:
   z=(y^(y>>d))&m
   y^=z|(z<<d)
  assert (y&((1<<P)-1))==(((f|(f<<P))>>a)&((1<<P)-1))
  data.append(f'({a},0x{x:x})')
 src=f'''import Sound
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 300000
namespace Reg{n}
def f : Nat := 0x{f:x}
def L : List Stage := [{",".join(f"({d},0x{m:x})" for d,m in L)}]
def cols : List (Nat × Nat) := [{",".join(data)}]
'''
 Path(f"RegularCert{n}.lean").write_text(src+f'''theorem certificate : check {n} {P} f L cols = true := by decide +kernel
theorem attained : Attains {n} {P} := sound certificate
#check attained
#print axioms attained
end Reg{n}
''')
 print('network',n,len(L),'stages')
for i in sys.argv[1:]:generate(int(i))
if "18" in sys.argv[1:]:
 import re
 def pack(m):
  h=m[0][2:]
  def split(h):
   if len(h)<=1024:return '0x'+h
   n=(len(h)+1)//2
   return '(join '+str(n*4)+' '+split(h[:-n])+' '+split(h[-n:])+')'
  return split(h)
 p=Path('RegularCert18.lean')
 s=re.sub('0x[0-9a-f]+',pack,p.read_text()).replace('namespace Reg18','namespace Reg18\ndef join (d x y : Nat) := (x <<< d) ||| y')
 p.write_text(s)
