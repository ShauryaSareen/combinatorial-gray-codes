"""Read the article's table directly and test representative lifts and rank weights."""
from math import comb, gcd
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from re import findall

if not __debug__:
    raise SystemExit('Please enable assertions.')

def orbit(x,n):
    return {(x<<j | x>>(n-j)) & ((1<<n)-1) for j in range(n)}

def check_table():
    table=(Path(__file__).resolve().parents[1]/'paper'/'square-table.tex').read_text()
    cases=shifts=0
    for row in table.splitlines():
        if not row or not row[0].isdigit():continue
        n,r,s=row.split('&')
        n,r=int(n),int(r)
        seq=list(map(int,findall(r'\d+',s.split('\\tabularnewline')[0])))
        labels={min(orbit(a,n)) for a in range(1<<n) if r<=a.bit_count()<=n-r}
        short=[a for a in labels if len(orbit(a,n))<n]
        for t in range(len(short)+1):
            for omit in combinations(short,t):
                q=[a for a in seq if a not in omit]
                if omit and r==3:
                    i,j=q.index(187),q.index(109)+1
                    q[i:j]=q[i:j][::-1]
                assert set(q)==labels-set(omit) and len(q)==len(set(q))
                assert len(orbit(q[0],n))==n
                states={q[0]}
                for b in q[1:]+q[:1]:
                    states={y for y in orbit(b,n) if any(1<=(x^y).bit_count()<=2 for x in states)}
                assert states==orbit(q[0],n)
                cases+=1
                shifts+=n
    assert (cases,shifts)==(18,148)
    print(cases,'orders including deletion cases,',shifts,'shifts verified')

def check_weights():
    for n in range(5,102,2):
        for r in range(1,n//2+1):
            def w(i):
                return (1+(-1 if (i-r)%2 else 1)*Fraction(comb(n-1,r-1),comb(n-1,i)))/n
            for i in range(r,n-r+1):
                assert i*w(i-1)+(n-i)*w(i)==1
                if i<n-r:assert 1<=n*n*w(i)<=2*n
    print('Exact rank weights verified for odd n from 5 through 101')

def check_directions():
    for n in range(11,10002,2):
        steps={11:[1,2,3,4],13:[1,2,3,6],15:[1,2,4,7]}.get(n,[1<<i for i in range(n.bit_length())])
        if steps[-1]==n-1:steps[-1]=7
        assert len({min(d,n-d) for d in steps})==len(steps)
        assert all(gcd(d,n)==1 for d in steps)
        mask=1
        for d in steps:mask|=mask<<d
        assert mask%(1<<n)==(1<<n)-1
    print('Unit directions and subset sums verified for odd n from 11 through 10001')

if __name__=='__main__':
    check_table()
    check_weights()
    check_directions()
