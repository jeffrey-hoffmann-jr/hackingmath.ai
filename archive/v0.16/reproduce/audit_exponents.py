"""Direct modular coefficient audit, independent of the symbolic carry encoding.
Checks all possible D and TD terms at the isolating targets for the specified finite dimensions.
Not an unbounded proof. Requires only Python; run without -O.
"""
from collections import defaultdict
if not __debug__:raise RuntimeError('Run without -O')
checks=0
for n in list(range(7,65))+[80,96,112,128]:
    M=(1<<n)-1; pairs={3*(1<<t)%M:t for t in range(n)}
    # Reverse lookup T exponents instead of expanding all TD products.
    terms=defaultdict(list)
    for i in range(1,n//2+1):
        for j in range(i):
            for l in range(n):terms[((2**i+1-3*2**j)*2**l)%M].append((i,j,l))
    for s in range(4,n//2+1):
        e=(-5*2**s-2)%M
        assert e not in terms
        observed={(*v,t) for r,t in pairs.items() for v in terms.get((e+r)%M,[])}
        expected={(s,0,0,s+1)}
        if n==2*s:expected.add((s,1,s,0))
        assert observed==expected,(n,s,observed,expected)
        checks+=1
    # Direct check of remaining trace terms; H has only one coefficient.
    for e,keep,expected in [(-46,[(0,'H'),(1,'A'),(-1,'B'),(3,'C'),(-3,'E')],('A',1,4)),(-21,[(0,'H'),(3,'C'),(-3,'E')],('C',0,3))]:
        found=[]
        for d,name in keep:
            for l in range(n if d else 1):
                r=d*2**l%M
                assert r!=e%M
                if (r-e)%M in pairs:found.append((name,l,pairs[(r-e)%M]))
        assert found==[expected],(n,e,found)
        checks+=1
print('PASS:',62,'dimensions (7–64, 80, 96, 112, 128);',checks,'isolating target checks by direct exponent matching.')
