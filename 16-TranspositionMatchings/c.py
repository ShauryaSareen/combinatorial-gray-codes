from itertools import permutations, combinations
import functools,sys
def odd(P):
 return sum(x>y for i,x in enumerate(P) for y in P[i+1:])%2
A,B=[[x for x in permutations(range(4)) if odd(x)==s] for s in (0,1)]
def bits(x):
 while x:
  yield (x&-x).bit_length()-1
  x-=x&-x
def codes(X,Y):
 return [sum(1<<j for j,y in enumerate(Y) if sum(a!=b for a,b in zip(x,y))==2) for x in X]
E,F=codes(A,B),codes(B,A)
