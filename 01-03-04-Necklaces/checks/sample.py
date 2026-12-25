from independent import verify
for n,m in [(1,16),(3,16),(5,10),(7,6),(9,4),(11,3),(13,2),(15,2),(17,2),(19,2),(21,2)]:
    for b in range(2,m+1):verify(b,n)
