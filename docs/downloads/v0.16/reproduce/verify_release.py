"""Independent-in-implementation finite verifier for papers 001 and 002.
No imports from the certificate generator. All arithmetic is exact; no dependencies.
Run with ordinary Python (not -O). Reads projected_certificates.json in this directory.
"""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import json, sys
from math import comb

if not __debug__: raise RuntimeError('Run without -O: assertions are verification checks.')
ROOT=Path(__file__).resolve().parent

def rem(a,p):
    while a.bit_length() >= p.bit_length(): a ^= p << (a.bit_length()-p.bit_length())
    return a

def multiply(a,b,p):
    # Build the unreduced carryless product, then divide by the modulus.
    r=0
    while b:
        bit=b & -b; r ^= a << (bit.bit_length()-1); b ^= bit
    return rem(r,p)

def power(a,e,p):
    out=1
    for bit in bin(e)[2:]:
        out=multiply(out,out,p)
        if bit=='1': out=multiply(out,a,p)
    return out

def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return a

def validate_field(n,p):
    assert p.bit_length()==n+1 and p&1
    a=2
    # Every reducible monic polynomial of degree n has an irreducible factor of degree <= n/2.
    for i in range(1,n+1):
        a=multiply(a,a,p)
        if i<=n//2: assert gcd(a^2,p)==1
    assert a==2

def insert(basis,v):
    # Low pivot rather than generator's high pivot.
    while v:
        low=v & -v
        if low not in basis: basis[low]=v; return
        v ^= basis[low]

def rank(rows):
    piv={}
    for r in rows: insert(piv,r)
    return len(piv)

def wedge(a,b,edges):
    return sum((((a>>i & 1)*(b>>j & 1)) ^ ((a>>j & 1)*(b>>i & 1)))<<r for r,(i,j) in enumerate(edges))

def prolongation_rank(rows,m,edges):
    triples={t:i for i,t in enumerate(combinations(range(m),3))}; piv={}
    for row in rows:
        pairs=[edges[i] for i in range(len(edges)) if row>>i&1]
        for j in range(m):
            r=0
            for a,b in pairs:
                if j not in (a,b):r ^= 1<<triples[tuple(sorted((a,b,j)))]
            insert(piv,r)
    return len(piv)

def parity(f,u,v,z=0):return f(z)^f(z^u)^f(z^v)^f(z^u^v)

def info(m,d):
    for s in range(d+1):
        for t in combinations(range(m),s):yield sum(1<<i for i in t)

def check(case):
    n,k,p,m=(case[x] for x in ('n','k','modulus','m')); q=1<<n; w=n-1
    assert m==2*n-1 and 0<k<q
    validate_field(n,p)
    # Projection removes the first nonzero coordinate of k, with the remaining coordinates packed in order.
    j=(k&-k).bit_length()-1
    def project(x):
        if x>>j&1:x^=k
        return (x&((1<<j)-1))|((x>>(j+1))<<j)
    cube=[power(x,3,p) for x in range(q)]; F=[project(x) for x in cube]
    ki=power(k,q-4,p)
    def tr(x):
        t=0
        for _ in range(n):t^=x;x=multiply(x,x,p)
        assert t in (0,1)
        return t
    sw=[tr(multiply(ki,power(x,9,p),p)) for x in range(q)]
    def goldpolar(a,b):return cube[a]^cube[b]^cube[a^b]
    # Paper 001: independent full singular-plane enumeration via t^2+t=k/a^3.
    roots={multiply(t,t,p)^t:t for t in range(q)}; assert len(roots)==q//2
    planes=set()
    for a in range(1,q):
        rhs=multiply(k,power(cube[a],q-2,p),p)
        if rhs in roots:
            b=multiply(a,roots[rhs],p); assert a!=b and b and goldpolar(a,b)==k
            planes.add(tuple(sorted((a,b,a^b))))
    assert len(planes)==case['singular_planes']
    edges=list(combinations(range(n),2)); piv={}
    def xpol(a,b):return F[a]^F[b]^F[a^b]^((sw[a]^sw[b]^sw[a^b])<<w)
    for a,b,c in sorted(planes):
        assert c==a^b and xpol(a,b)==0
        insert(piv,wedge(a,b,edges))
    assert len(piv)==comb(n,2)-n
    assert rank(xpol(1<<a,1<<b) for a,b in edges)==n
    assert prolongation_rank(piv.values(),n,edges)==comb(n,3)
    # Paper 002: do not trust supplied signs/ranks, compute from truth-function evaluations.
    edges=list(combinations(range(m),2)); R=comb(m,2)-2*n
    selected=[tuple(x) for x in case['selected']]; signs=case['signs']; extra=tuple(case['extra_saturated'])
    assert len(selected)==len(signs)==R
    def dot(x,y):return (x&y).bit_count()&1
    def ref(z):return dot(z>>n,F[z&(q-1)])
    def ker(z):
        x=z&(q-1);y=z>>n
        # Pack values of 4n proposed independent functions: affine, projected cube, switched trace, cross terms.
        v=1|(z<<1)|(F[x]<<(m+1))|(sw[x]<<(m+1+w))
        for i in range(n):v|=dot(y,project(goldpolar(x,1<<i)))<<(m+2+w+i)
        return v
    assert rank(ker(z) for z in info(m,2))==4*n
    rows=[]; augmented=[]; count=0
    for idx,(u,v) in enumerate(selected+[extra]):
        assert 0<u<1<<m and 0<v<1<<m and u!=v
        r=wedge(u,v,edges); s=parity(ref,u,v)
        if idx<R:assert s==signs[idx];rows.append(r)
        augmented.append(r|(s<<len(edges)))
        for z in info(m,1):
            assert parity(ref,u,v,z)==s
            assert parity(ker,u,v,z)==0
            count+=1
    assert rank(rows)==R and rank(augmented)==R+1
    assert rank([a&((1<<len(edges))-1) for a in augmented])==R
    assert prolongation_rank(rows,m,edges)==comb(m,3)-1
    u,v=case['zero_probe']; vals={parity(ref,u,v,z) for z in info(m,1)}
    assert vals=={0,1} # P0 is cubic, hence this second derivative is nonconstant affine and balanced.
    print(f'n={n:2} k={k:2} | scalar planes={len(planes):4} rank2={len(piv):3} cubic nullity=0 | lift rank2={R:3} cubic nullity=1 probes={R+1:3} fiber bits={4*n:2} checks={count:5}',flush=True)
    return count

if __name__=='__main__':
    cases=json.loads((ROOT/'projected_certificates.json').read_text()); groups=defaultdict(list)
    for case in cases:groups[case['n']].append(case)
    assert sorted(groups)==list(range(7,13))
    for n,group in groups.items():
        p=group[0]['modulus']; assert all(c['modulus']==p for c in group)
        assert len(group)==(1 if n%2 else 3)
        if n%2==0:assert len({power(c['k'],((1<<n)-1)//3,p) for c in group})==3
    print('Python',sys.version.split()[0],'; exact carryless arithmetic; no generator imports')
    count=sum(check(c) for c in cases)
    print(f'PASS: {len(cases)} projection cases; {count} direct reference and packed-kernel parity check pairs; both finite classifications verified.')
