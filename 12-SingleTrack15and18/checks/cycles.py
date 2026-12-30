"""Independent column bit-vectors, adjacency masks and row sieve. Python 3.10+."""
from pathlib import Path
from hashlib import sha256
D=Path(__file__).resolve().parents[1]/'data'
if not __debug__: raise RuntimeError('disable optimization')
def require(v,why):
    if not v: raise ValueError(why)
def read(name):
    a,b=(D/(name+'.txt')).read_text('ascii').splitlines()
    return list(map(int,a.split())),b
def verify(heads,s,n,P):
    require(len(heads)==len(set(heads))==n and all(0<=a<P for a in heads),'heads')
    require(len(s)==P and set(s)=={'0','1'},'track')
    mask=(1<<P)-1
    def roll(x,r):
        return ((x<<r)&mask)|(x>>(P-r))
    f=int(s,2)
    b=f^roll(f,1)
    require(b.bit_count()*n==P,'activity')
    change=format(b,'0%db'%P)
    m=(change+change).index(change,1)
    require((s+s).index(s,1)==P and m in (P,P//2),'least period')
    if m<P: require(roll(f,m)==(mask^f),'half complement')
    used=0
    rows=[0]*P
    for j,a in enumerate(heads):
        c=roll(f,a)
        e=roll(b,a)
        require(not used&e and c^roll(c,1)==e,'edge overlap')
        used|=e
        col=format(c,'0%db'%P)
        require((s+s).index(col)==a,'shift')
        for t,value in enumerate(col):
            if value=='1':rows[t]|=1<<j
    require(used==mask,'uncovered edge')
    require(len(set(rows))==P and min(rows)>=0 and max(rows)<1<<n,'rows')
    assert all((x^y).bit_count()==1 for x,y in zip(rows,rows[1:]+rows[:1]))
    A={a%m for a in heads}
    assert len(A)==n
    group=[r for r in range(m) if (min(A)+r)%m in A and {(a+r)%m for a in A}==A]
    missing=set(range(1<<n))-set(rows)
    if (n,P)==(18,262080):
        U=set(range(0,P,P//9))
        assert A==U|{(u-P//4)%P for u in U} and A!=U|{(u+P//4)%P for u in U}
        assert {(a+P//4)%P for a in A}==U|{(u+P//4)%P for u in U}
        assert missing=={4161*j for j in range(64)}
    if (n,P)==(15,32760):
        assert A=={(728*i+6552*j)%P for i in range(3) for j in range(5)}
        assert missing=={31*((j&1)+32*((j>>1)&1)+1024*(j>>2)) for j in range(8)}
    if len(group)==n:assert A=={(min(A)+k*(m//n))%m for k in range(n)}
    print('rows',P,'first,last',rows[0],rows[-1],'closure head',(rows[-1]^rows[0]).bit_length()-1,
          'flips/head',P//n,'omissions',len(missing),'least change period',m,'K',P//m,'head stabilizers (raw,reduced)',
          sum(all((a+r)%P in heads for a in heads) for r in heads),len(group))
    print('rows 3 bytes little endian',sha256(b''.join(x.to_bytes(3,'little') for x in rows)).hexdigest())
    return P//m,len(group)
def develop(n,s):
    initial,*lines=(D/f'moves{n}.dat').read_text().splitlines()
    m,d,l,B={15:(45,9,3,728),18:(36,4,2,7280)}[n]
    assert len(initial)==m and len(lines)==B
    v=int(initial[::-1],2)
    for t,line in enumerate(lines):
        assert v==int(s[t::B][::-1],2)
        J=list(map(int,line.split()))
        assert len(J)==d//l and all(0<=u<m for u in J)
        assert sorted(u%d for u in J)==list(range(J[0]%l,d,l))
        v^=sum(1<<j for j in J)
    assert v==int((initial[1:]+initial[0])[::-1],2)
    print('schedule matches, twist +1',B)
for name,n,P,K,h in [('track15',15,32730,1,15),('optimal15',15,32760,1,5),('track18',18,262044,2,18),('optimal18',18,262080,1,9),('second18',18,262044,2,18)]:
    print(name)
    a,s=read(name)
    assert a[0]==0 and verify(a,s,n,P)==(K,h)
    if name.startswith('optimal'): develop(n,s)
    for heads,bits in [(a[:-1]+[a[0]],s),(a[:-1]+[(a[-1]+1)%P],s),(a,str(1-int(s[0]))+s[1:])]:
        try: verify(heads,bits,n,P)
        except ValueError as e: print('rejected',e)
        else: raise AssertionError('bad certificate accepted')
print('PASS')
