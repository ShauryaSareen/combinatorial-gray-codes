import runpy
d=runpy.run_path('../test_square.py')
certs,rot=d['CERTS'],d['rot']
with open('SmallBands.lean','w') as f:
 f.write(open('define').read())
 for (n,r),L in certs.items():
    t={0:[0]}
    for a,b in zip(L,L[1:]+L[:1]):
        t={j:s+[j] for i,s in t.items() for j in range(n) if 1<=(rot(a,n,i)^rot(b,n,j)).bit_count()<=2}
    C=[t[i] for i in range(n)]
    f.write(f'\ndef order{n}{r} : List Nat := {L}\ndef rotations{n}{r} : List (List Nat) :=\n  {C}\ntheorem test{n}{r} : check {n} {r} order{n}{r} rotations{n}{r} = true := by decide +kernel\n')
 f.write('end ShortBands\n')
