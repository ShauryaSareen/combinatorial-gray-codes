"""Independent checks on raw lists from lift.py using integer rotation and orbit mass."""
import lift,sys,hashlib
def verify(b,n):
 words=lift.neck(b,n)
 assert words[0]==(0,)*n and words[-1]==(b-1,)*n
 prev=None; seen=set(); mass=0; digest=hashlib.sha256()
 for w in words:
  assert len(w)==n and min(w)>=0 and max(w)<b
  digest.update(bytes(w))
  if prev is not None:
   assert abs(sum(w)-sum(prev))==1 and sum(u!=v for u,v in zip(w,prev))==1
   if len(set(w))==1 or len(set(prev))==1:assert sum(w)>sum(prev)
  val=0
  for z in w: val=val*b+z
  v=key=val
  for period in range(1,n+1):
   v=(v%b)*(b**(n-1))+v//b
   key=min(key,v)
   if v==val: break
  assert v==val and key not in seen
  seen.add(key);mass+=period;prev=w
 assert mass==b**n
 print(b,n,len(seen),mass,digest.hexdigest(),flush=True)
 lift.neck.cache_clear();lift.corner.cache_clear()
if __name__=='__main__':
 for n,m in [(1,16),(3,16),(5,10),(7,6),(9,5),(11,3),(13,2),(15,3),(17,2),(19,2),(21,2)]:
  for b in range(2,m+1):verify(b,n)
