from pathlib import Path
import runpy
p=Path(__file__).resolve().parent
d=runpy.run_path(str(p.parent/'test_square.py'))
rot=d['rot']
src=(p.parent/'SmallBands'/'define').read_text().replace('def check (n r : Nat)','def check (n r : Nat) (omitLabels : List Nat)').replace('sort L == labels n r','sort L == (labels n r).filter (fun x => !(omitLabels.contains x))')
inspect='import SmallBands\n#print ShortBands.check\n#print ShortBands.realizes\n'
names=[]
for r in range(1,4):
    original=d['CERTS'][9,r]
    for v,omit in enumerate(([73],[219],[73,219]),1):
        L=[x for x in original if x not in omit]
        if r==3:
            i,j=L.index(187),L.index(109)+1
            L[i:j]=L[i:j][::-1]
        assert sorted(L)==[x for x in range(512) if x not in omit and r<=x.bit_count()<=9-r and all(x<=rot(x,9,j) for j in range(9))]
        t={0:[0]}
        for a,b in zip(L,L[1:]+L[:1]):
            t={j:s+[j] for i,s in t.items() for j in range(9) if 1<=(rot(a,9,i)^rot(b,9,j)).bit_count()<=2}
        assert len(t)==9
        print('n=9',r,omit,len(L),'all rotations verified')
        C=[t[i] for i in range(9)]
        k=f'{r}{v}'
        src+=f'\ndef ord{k} : List Nat := {L}\ndef witness{k} : List (List Nat) :=\n  {C}\ntheorem deletion{k} : check 9 {r} {omit} ord{k} witness{k} = true := by decide +kernel\n'
        names.append(chr(96)+'ShortBands.deletion'+k)
        inspect+=f'#check ShortBands.deletion{k}\n#print axioms ShortBands.deletion{k}\n'
s=(p.parent/'SmallBands'/'Kernel.lean').read_text()
s=s[:s.index('for n in [')]+ 'for n in ['+', '.join(names)+s[s.index('] do',s.index('for n in [')):]
(p/'Kernel.lean').write_text(s)
(p/'SmallBands.lean').write_text(src+'end ShortBands\n')
(p/'Inspect.lean').write_text(inspect)
