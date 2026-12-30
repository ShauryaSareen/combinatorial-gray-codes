from itertools import product
def tours():
    count=0
    for t in range(1,9):
        f=[(i+1)%(4*t) for i in range(4*t)]
        order=[z%(4*t) for i in range(t) for z in (4*i+3,4*i+4,4*i+1,4*i+6)]
        g=dict(zip(order,order[1:]+order[:1]))
        assert len(g)==4*t
        def success(m,R):
            i=0
            for j in range(1,4*t+1):
                bit=(i//4)*2+(i%2)
                i=R[i^(2*((m>>bit)&1))]
                if i==0: return j==4*t
        both=[m for m in range(4**t) if success(m,f) and success(m,g)]
        assert both==[0,4**t-1]
        diff={f[i]:g[i] for i in range(4*t)}
        seen=set()
        cycles=0
        for i in diff:
            if i in seen: continue
            cycles+=1
            while i not in seen:
                seen.add(i)
                i=diff[i]
        assert 4*t-cycles==2*t-2
        count+=4**t
    print('Simultaneous return settings',count)

tours()
