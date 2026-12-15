"""Fresh construction of optimal projected-lift certificates, no prior imports/data.
Enumerate singular planes; generate annihilator probes; greedily choose wedge basis;
verify cubic prolongation and an explicit compatible space. Exact standard Python.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
MODS={7:0x83,8:0x11b,9:0x211,10:0x409,11:0x805,12:0x1053}

def mul(a,b,p):
    r=0; q=1<<(p.bit_length()-1)
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&q:a^=p
    return r

def power(a,e,p):
    r=1
    while e:
        if e&1:r=mul(r,a,p)
        a=mul(a,a,p);e>>=1
    return r

def rem(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

def irreducible(n,p):
    x=2
    for i in range(1,n+1):
        x=mul(x,x,p)
        if i<=n//2 and gcd(x^2,p)!=1:return False
    return x==2

def add(basis,row):
    while row:
        i=row.bit_length()-1
        if i in basis:row^=basis[i]
        else:basis[i]=row;return True
    return False

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b

def perp(basis,width):
    for j in range(width):
        if j in basis:continue
        v=1<<j
        for i,r in sorted(basis.items()):
            if (v&r).bit_count()&1:v^=1<<i
        assert all(not ((v&r).bit_count()&1) for r in basis.values())
        yield v

def dot(a,b):return (a&b).bit_count()&1

def run(n,p,k,roots):
    q=1<<n;m=2*n-1;w=n-1;mask=(1<<w)-1;ix=(k&-k).bit_length()-1
    def project(a):
        if a>>ix&1:a^=k
        return (a&((1<<ix)-1))|((a>>(ix+1))<<ix)
    def B(a,b):return mul(mul(a,b,p),a^b,p)
    def F(a):return project(power(a,3,p))
    def trace(a):
        t=0
        for _ in range(n):t^=a;a=mul(a,a,p)
        assert t in (0,1);return t
    def sw(a):return trace(mul(power(k,q-4,p),power(a,9,p),p))
    edges=list(combinations(range(m),2));triples=list(combinations(range(m),3));tid={t:i for i,t in enumerate(triples)}
    def wedge(a,b):return sum(((((a>>i)&1)*((b>>j)&1))^(((b>>i)&1)*((a>>j)&1)))<<r for r,(i,j) in enumerate(edges))
    def parts(u,v):return u&(q-1),u>>n,v&(q-1),v>>n
    def saturation(u,v):
        a,c,b,d=parts(u,v)
        if project(B(a,b)):return None
        if any(dot(c,project(B(b,1<<i)))^dot(d,project(B(a,1<<i))) for i in range(n)):return None
        return dot(c,F(b))^dot(d,F(a))
    # Solve t^2+t=k/a^3, taking the smallest plane representative.
    planes=[]
    for a in range(1,q):
        z=mul(k,power(a,q-4,p),p)
        if z in roots:
            b=mul(a,roots[z],p);c=a^b
            if a==min(a,b,c):
                b=min(b,c);assert B(a,b)==k;planes.append((a,b))
    # A deterministic basis of singular wedges suffices for the x-only block,
    # but we scan all planes for cross constraints independently of prior proofs.
    piv={};aug={};selected=[];signs=[];extra=None;candidate_count=0
    def consider(u,v):
        nonlocal extra,candidate_count
        s=saturation(u,v);assert s is not None;candidate_count+=1
        r=wedge(u,v)
        increased=add(aug,r|(s<<len(edges)))
        if add(piv,r):selected.append((u,v));signs.append(s)
        elif increased and extra is None:extra=(u,v)
    for i,j in combinations(range(n,m),2):consider(1<<i,1<<j)
    R=comb(m,2)-2*n
    for a,b in planes:
        consider(a,b)
        joint={}
        for i in range(n):
            t=1<<i;add(joint,project(B(a,t))|(project(B(b,t))<<w))
        assert len(joint)==n-2
        for v in perp(joint,2*w):
            r,s=v&mask,v>>w;consider(a|(s<<n),b|(r<<n))
        if len(piv)==R and extra is not None:break
    assert len(piv)==R and len(aug)==R+1 and extra is not None
    cubic={}
    for row in piv.values():
        pairs=[edges[i] for i in bits(row)]
        for j in range(m):
            r=0
            for a,b in pairs:
                if j not in (a,b):r^=1<<tid[tuple(sorted((a,b,j)))]
            add(cubic,r)
    assert len(cubic)==len(triples)-1
    # Explicit kernel functions (packed outputs) known to have degree <=2.
    def kernel(z):
        x=z&(q-1);y=z>>n
        return 1|(z<<1)|(F(x)<<(m+1))|(sw(x)<<(m+n))|sum(dot(y,project(B(x,1<<i)))<<(m+n+1+i) for i in range(n))
    known={}
    for z in [0]+[1<<i for i in range(m)]+[(1<<i)|(1<<j) for i,j in edges]:add(known,kernel(z))
    assert len(known)==4*n
    for u,v in selected+[extra]:assert kernel(0)^kernel(u)^kernel(v)^kernel(u^v)==0
    # Fresh direct reference checks on an affine information set, not full sums.
    def ref(z):return dot(z>>n,F(z&(q-1)))
    checks=0
    for u,v in selected+[extra]:
        s=saturation(u,v)
        for z in [0]+[1<<i for i in range(m)]:
            assert ref(z)^ref(z^u)^ref(z^v)^ref(z^u^v)==s;checks+=1
    zero=next((a,b) for a,b in combinations([1<<i for i in range(n)],2) if project(B(a,b)))
    assert saturation(*zero) is None
    result=dict(n=n,k=k,modulus=p,m=m,singular_planes=len(planes),candidate_probes=candidate_count,rank2=len(piv),rank3=len(cubic),affine_checks=checks,nullity=4*n,min_probes=R+1,selected=selected,signs=signs,zero_probe=zero,extra_saturated=extra)
    print({k:v for k,v in result.items() if k not in ('selected','signs')},flush=True)
    return result

if __name__=='__main__':
    results=[]
    for n,p in MODS.items():
        assert irreducible(n,p),(n,hex(p))
        q=1<<n;roots={mul(t,t,p)^t:t for t in range(q)};assert len(roots)==q//2
        reps={}
        for k in range(1,q):
            key=power(k,(q-1)//3,p) if n%2==0 else 1
            if key not in reps:reps[key]=k
            if len(reps)==(3 if n%2==0 else 1):break
        for k in reps.values():results.append(run(n,p,k,roots))
    (ROOT/'projected_certificates.json').write_text(json.dumps(results,indent=2)+'\n')
    print('TOTAL',len(results),'cases',sum(r['singular_planes'] for r in results),'singular planes',sum(r['candidate_probes'] for r in results),'candidate probes',sum(r['affine_checks'] for r in results),'affine checks')
