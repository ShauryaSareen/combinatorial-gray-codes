from itertools import product
def lags():
    total=0
    for a,k,b in [(2,9,3),(3,7,2),(4,6,2),(6,5,1),(8,4,1)]:
        ds=range(1,k*(k-2*b))
        c=[0]*(max(ds)+1)
        for x in product(range(a),repeat=k):
            w=list(x)
            for j in range(max(ds)+b-k):
                w.append((w[j]+w[j+1])%a)
            for d in ds:
                c[d]+=w[:b]==w[d:d+b]
        assert all(c[d]==a**(k-b) for d in ds)
        total+=len(ds)
    print('Register lag counts',total)

lags()
