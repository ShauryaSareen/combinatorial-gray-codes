"""Independent check linking deposited data with the four Lean witnesses."""
from pathlib import Path
import re

def nat(value):
    tokens=iter(re.findall(r'0x[0-9a-f]+|\d+|join',value))
    def parse():
        x=next(tokens)
        if x!='join':
            return int(x,0)
        d=int(next(tokens))
        u,v=parse(),parse()
        assert v.bit_length()<=d
        return (u<<d)|v
    n=parse()
    assert next(tokens,None) is None
    return n

for n in [15,18]:
    for tag,src in [('optimal','Cert'),('track','RegularCert')]:
        name=f'{tag}{n}'
        h,b=Path(f'data/{name}.txt').read_text().splitlines()
        p=len(b)
        offsets=list(map(int,h.split()))
        lean=Path(f'lean/{src}{n}.lean').read_text()
        f=nat(re.search(r'def f : Nat := (.*)',lean)[1])
        assert f==int(b[::-1],2)
        line=re.search(r'def cols .*? := (.*)',lean)[1]
        cols=list(map(int,re.findall(r'\((\d+),',line)))
        assert len(cols)==len(offsets)==n
        if n==18 and tag=='track':
            assert b[:p//2].translate(str.maketrans('01','10'))==b[p//2:]
            assert sorted(i%(p//2) for i in cols)==sorted(i%(p//2) for i in offsets)
        else:
            assert sorted(cols)==sorted(offsets)
        print(name,p,'bits and reduced offsets agree')
