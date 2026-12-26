from star import construct, odd, walk, factorial, permutations, Counter
def run(n):
    m=n-1
    X=tuple(range(1,m))
    tests=relabels=0; types=set()
    for t in permutations(X):
        if odd(t)!=n%2:continue
        def lab(a):return t[a-1] if a<m else a
        r=X
        for _ in range(m):r=tuple(map(lab,r))
        if r!=X:continue
        if n==9:
            seen=set(); lengths=[]
            for i in X:
                if i in seen:continue
                k=0
                while i not in seen:seen.add(i);k+=1;i=lab(i)
                lengths.append(k)
            key=tuple(sorted(lengths))
            if key in types:continue
            types.add(key)
        start,w,s=construct(n,t)
        moves=[1+(i-1+j*s)%m for j in range(m) for i in w]
        assert Counter(moves)=={i:n*factorial(n-2) for i in range(1,n)}
        seen=set()
        for v in walk(start,moves):seen.add(v)
        assert v==start and len(seen)==len(moves)==factorial(n)
        # Test the actual generator, including its action on the center.
        def action(v):return tuple(map(lab,(v[0],v[-1])+v[1:-1]))
        block=pow(s,-1,m)
        expected=list(walk(start,moves))[block*len(w)]
        assert action(start)==expected
        tests+=1
        relabels+=t[2]!=3
    print("one per conjugacy class" if n==9 else "exhaustive", n,tests,'admissible twists,',relabels,'moving 3')
if __name__=='__main__':
    for n in (7,8,9):run(n)
