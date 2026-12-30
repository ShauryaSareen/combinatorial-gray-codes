from itertools import product,combinations
def rank(a):
 d={}
 for x in a:
  while x:
   i=x.bit_length()
   if i not in d:d[i]=x;break
   x^=d[i]
 return len(d)
def nonsing(m,n,X,Y):
 return rank([(m>>(n*i))&Y for i in range(n) if X>>i&1])==X.bit_count()==Y.bit_count()
for n in range(1,4):
 full=(1<<n)-1
 matrices=[m for m in range(1<<(n*n)) if nonsing(m,n,full,full)]
 hist={}
 for a,b in product(matrices,repeat=2):
  d=2*rank([((a^b)>>(i*n))&full for i in range(n)])
  size=min(X.bit_count()+Y.bit_count() for X in range(1,full+1) for Y in range(1,full+1) if nonsing(a,n,X,Y) and nonsing(b,n,X,Y))
  assert size<=d+2
  hist[d]=max(size,hist.get(d,0))
 print('order, pairs, max minimum size by rank',2*n,len(matrices)**2,hist)
def order(w):
 p=[0]*len(w)
 for i,j in zip(w,w[1:]+w[:1]):p[i]=j
 return p
def cycles(p):
 seen=set();c=0
 for i in range(len(p)):
  if i not in seen:
   c+=1
   while i not in seen:seen.add(i);i=p[i]
 return c
for t in range(2,10):
 a=[];b=[]
 for i in range(t):
  x=4*i;y=x+2;z=(x+4)%(4*t)
  a.extend([x,y,x+1,y+1]);b.extend([y+1,z,y,z+1])
 A=order(a);B=order(b)
 R=[0]*(4*t)
 for i in range(4*t):R[A[i]]=B[i]
 d=4*t-cycles(R);assert d==2*t-2
 S=[]
 for m in range(1<<(2*t)):
  if all(cycles([p[i^(m>>(i//2)&1)] for i in range(4*t)])==1 for p in (A,B)):S.append(m)
 assert S==[0,(1<<(2*t))-1]
 print('sharp example',d,2*t,S)
word=[6,3,4,1,0,7,1,2,5,4,6,7,5,0,3,2]
def count(mask):
 p=list(range(1,16))+[0]
 for j in range(8):
  if mask>>j&1:
   i,k=[i for i,u in enumerate(word) if u==j]
   p[i],p[k]=p[k],p[i]
 return cycles(p)
ok=[m for m in range(64) if count(m)==count(m|192)==1]
assert ok==[0,63]
print("distance two, all 64 settings", ok)
