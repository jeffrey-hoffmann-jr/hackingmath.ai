"""Exact bounded check of the joined direct/product collision statements."""
from collections import defaultdict
cases = direct = product = 0
for n in range(8, 101):
    M = (1 << n) - 1
    powers = [1 << p for p in range(n)]
    edge = [(powers[u] + powers[(u+1)%n]) % M for u in range(n)]
    pairs = defaultdict(list)
    for u in range(n):
        for t in range(n):
            pairs[(edge[u]+edge[t])%M].append((u,t))
    for s in range(4,n//2+1):
        observed = set()
        for i in range(1,n//2+1):
            for l in range(n):
                left=(2+powers[s]+powers[s+2]+powers[l]+powers[(i+l)%n])%M
                for j in range(i):
                    u=(j+l)%n
                    cases+=1
                    assert left != edge[u], (n,s,i,j,l,'direct')
                    for v,t in pairs.get(left, ()):
                        if v == u:
                            observed.add((i,j,l,t))
        expected={(s,0,0,s+1)}
        if n==2*s: expected.add((s,1,s,0))
        assert observed==expected,(n,s,observed,expected)
        product+=len(observed)
        direct+=1
print(f'PASS: {cases:,} index configurations; {direct:,} (n,s) targets; {product:,} expected product collisions; no direct collisions')
