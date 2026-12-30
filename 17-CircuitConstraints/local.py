"""Enumerate all singular subspaces, and independently recompute ordering rows."""
from itertools import product,combinations
def q(v):return ((v&3)==3)^((v&12)==12)
def relations():
    V=[i for i in range(1,16) if not q(i)]
    yield {0}
    for v in V:yield {0,v}
    for v,w in combinations(V,2):
        if v^w>w and not q(v^w):yield {0,v,w,v^w}
def innovation(L,l,r):
    return int(any(not v&1 and (not l or not v&2) and (not r or not v&4) and v&(8 if r else 4) for v in L))
def test():
    n=0
    for L in relations():
        for parity in (0,1):
            z=innovation(L,0,parity)+innovation(L,1,1^parity)
            assert z<=1
            if not L&{1,2,4,8,10} and parity:
                assert L<={0,6,9,15} or L<={0,5}
                assert not z
            if not L&{1,2,4,8,10} and not parity and len(L)>1:
                for v in L:
                    if v:
                        assert v in [5,15] or v^(2 if v&4 else 0)^(8 if v&1 else 0) in [1,2,4,8]
            # transmission when the left t is unknown and the right one recorded
            if parity:
                wire={(v&1,v>>3) for v in L if not v&4}
                if wire=={(0,0),(1,1)}:assert z==0
            else:
                for mask in (5,10):
                    if {v&mask for v in L if mask==5 or not v&5}=={0,mask}:assert z==0
            n+=1
    print('relation and parity pairs',n)
def rank(rows):
    h={}
    for x in rows:
        while x:
            k=x.bit_length()
            if k in h:x^=h[k]
            else:h[k]=x;break
    return len(h)
def order():
    for types in ('AAA','AAB','BBA','BBB','BCA'):
        a=[];b=[]
        for bits in product(range(2),repeat=3):
            M=[[0]*4 for _ in range(4)]
            for i in range(4):M[i][i]=6
            for (i,j),t,r in zip([(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)],'CAA'+types,(0,1,0)+bits):
                x='ABC'.index(t);u=x+1;v=(x+1)%3+1
                if r:u,v=v,u
                def block(u,v):return ((u&1)*v)|((u>>1)*v<<2)
                M[i][j]=block(u,v);M[j][i]=block(v,u)
            def invertible(Z):
                return rank([sum(((x>>(2*k))&3)<<(2*j) for j,x in enumerate(row)) for row in Z for k in [0,1]])==2*len(Z)
            if not all(invertible([[M[i][j] for j in D] for i in D]) for D in combinations(range(4),3)):continue
            a.append(''.join(map(str,bits)))
            if invertible([[M[i][j]^M[i][3]^M[3][j]^6 for j in range(3)] for i in range(3)]):b.append(a[-1])
        s='| '+types+' | '+', '.join(a)+' | '+(', '.join(b) or 'none')+' |'
        print(s)
        assert s in open('comparisons.txt').read()
if __name__=='__main__':test();order()
