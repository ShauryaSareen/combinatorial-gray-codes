from fractions import Fraction as F
a=F(981,1000)
b=F(567,500)
assert a**20*b**3<1
for d in range(4,9):
    c=a**2*b**(2*(d-4))
    assert (d*d-c)**(d+1)<c*d**d*(d+1)**(d+1)
    print(d, 'stationary point inequality verified')
assert a**2*b**10>F(3*9,8) and b**2>F(10,9)
print('tail and path contraction verified')

# exp(12 J(x,y)) with x=i/12, y=j/12; optional scale
def weight(i,j,scale=1):
    n=12*scale
    return F(n-i,n)**(n-i)*F(n-j,n)**(n-j)/F(n-i-j,n)**(n-i-j)
def entropy(i,t,h):
    return F(12*t,i)**(2*i)*F(12*h,12-2*i)**(12-2*i)
def bound(t,s,b,i,j):
    D,E=divmod(37-2*t-b*s,t)
    U,V=divmod(38-2*s-t,s)
    return (entropy(i,t,2)/t**12*(entropy(j,s,1)/(s-1)**12)**b
            *weight(i,i)**D*weight(j,j)**(U*b)*weight(i,j)**(2*b)
            *weight(i,i,t)**E*weight(j,j,s)**(V*b))
triples=[(t,s,b) for t in range(1,13) for s in range(2,20) for b in range(1,19)
         if 3*t+b*s<=37 and 2*s+t<=38]
assert len(triples)==433
v,p=min((max(bound(*k,i,j) for i,j in [(2,3),(3,4),(3,2),(3,3)]),k) for k in triples)
assert v>F(7,5)
print('37-degree budget profiles verified',len(triples))
print('minimum lower bound for exp(12 F) >7/5 at',p)
