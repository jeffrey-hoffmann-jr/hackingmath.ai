"""Unbounded symbolic audit of cyclic exponent isolation, using libz3.
Integer dimensions, not bounded bit vectors. Generated SMT-LIB files are standalone.
"""
import ctypes as C, ctypes.util, pathlib, time
from itertools import combinations, combinations_with_replacement
ROOT=pathlib.Path(__file__).parent
OUT=ROOT/'parallax_030_smt'; OUT.mkdir(exist_ok=True)
lib=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
for name,args,rest in [('Z3_mk_config',[],C.c_void_p),('Z3_mk_context',[C.c_void_p],C.c_void_p),('Z3_del_config',[C.c_void_p],None),('Z3_del_context',[C.c_void_p],None),('Z3_eval_smtlib2_string',[C.c_void_p,C.c_char_p],C.c_char_p),('Z3_get_full_version',[],C.c_char_p)]:
    f=getattr(lib,name);f.argtypes=args;f.restype=rest

def op(s,*a):return '('+' '.join([s,*map(str,a)])+')'
def AND(*a):return op('and',*a) if a else 'true'
def OR(*a):return op('or',*a) if a else 'false'
def eq(a,b):return op('=',a,b)
def no(a):return op('not',a)
def ite(a,b,c):return op('ite',a,b,c)
def add(a,b):return op('+',a,b)
def wrap(a):return ite(op('>=',a,'n'),op('-',a,'n'),a)
def interval(v):return AND(op('<=',0,v),op('<',v,'n'))
def pair(v):return [v,wrap(add(v,1))]

class Problem:
    def __init__(self,name,variables=(),extra=()):
        self.name=name;self.lines=['(set-logic QF_LIA)','(set-option :timeout 20000)','(declare-const n Int)','(assert (>= n 7))'];self.uid=0
        for v in variables:self.lines.append(f'(declare-const {v} Int)')
        for e in extra:self.add(e)
    def add(self,x):self.lines.append(f'(assert {x})')
    def bind(self,e,ty='Int'):
        self.uid+=1;v=f'w{self.uid}';self.lines.append(f'(declare-const {v} {ty})');self.add(eq(v,e));return v
    def norm(self,positions):
        # -1 is absent. Carry the first equal active pair, at most m-1 times.
        assert len(positions)<=6
        a=[self.bind(x) for x in positions]
        for x in a:self.add(interval(x))
        for _ in range(max(0,len(a)-1)):
            choices=[];seen='false'
            for i,j in combinations(range(len(a)),2):
                c=self.bind(AND(op('>=',a[i],0),eq(a[i],a[j])),'Bool')
                choices.append((i,j,self.bind(AND(c,no(seen)),'Bool')))
                seen=self.bind(OR(seen,c),'Bool')
            b=[]
            for i,x in enumerate(a):
                inc=OR(*(c for p,q,c in choices if p==i));drop=OR(*(c for p,q,c in choices if q==i))
                b.append(self.bind(ite(drop,'(- 1)',ite(inc,wrap(add(x,1)),x))))
            a=b
        # Distinctness follows from termination; assert explicitly to catch bugs.
        for i,j in combinations(range(len(a)),2):self.add(OR(op('<',a[i],0),no(eq(a[i],a[j]))))
        return a
    def congruent(self,l,r):
        a=self.norm(l);b=self.norm(r)
        return AND(*(OR(op('<',x,0),*(eq(x,y) for y in b)) for x in a),*(OR(op('<',y,0),*(eq(y,x) for x in a)) for y in b))
    def run(self,expect="unsat"):
        script='\n'.join(self.lines+['(check-sat)'])+'\n';(OUT/(self.name+'.smt2')).write_text(script)
        cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
        start=time.monotonic();out=lib.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip();elapsed=time.monotonic()-start
        if out=='sat' and expect!='sat':print(lib.Z3_eval_smtlib2_string(ctx,b'(get-model)').decode(),flush=True)
        lib.Z3_del_context(ctx)
        print(self.name,out,f'{elapsed:.3f}s',flush=True)
        return out

def high(product,missing=False,control=None):
    p=Problem('high_'+('product' if product else 'direct')+('_missing' if missing else '_unexpected'),('s','i','j','l')+(('t',) if product else ()),[op('>=','s',4),op('<=',op('*',2,'s'),'n'),op('>=','i',1),op('<=',op('*',2,'i'),'n'),op('<=',0,'j'),op('<','j','i'),interval('l')]+([interval('t')] if product else []))
    actual=p.congruent([wrap(add('i','l')),'l',1,'s',add('s',2)],pair(wrap(add('j','l')))+(pair('t') if product else []))
    expected=OR(AND(eq('i','s'),eq('j',0),eq('l',0),eq('t',add('s',1))),AND(eq('n',op('*',2,'s')),eq('i','s'),eq('j',1),eq('l','s'),eq('t',0))) if product else 'false'
    if control is not None:
        p.name='control_high_'+str(control[0])+'_'+str(control[3]);p.add(actual)
        for v,x in zip(('n','s','i','j','l','t'),control):p.add(eq(v,x))
        return p.run('sat')
    p.add(AND(expected,no(actual)) if missing else AND(actual,no(expected)));return p.run()

def low(target,positions,terms,expected):
    out=[]
    for name,sign,weight in terms:
        for product in [False,True]:
            vars=() if name=='H' else ('l',)
            if product:vars+=('t',)
            for missing in ([False,True] if (name,product)==expected[:2] else [False]):
                p=Problem(f'low{target}_{name}_{"product" if product else "direct"}_{"missing" if missing else "unexpected"}',vars,[interval(v) for v in vars])
                l=list(positions);r=[];a=[] if weight==0 else (['l'] if weight==1 else pair('l'))
                (l if sign==1 else r).extend(a)
                if product:r+=pair('t')
                actual=p.congruent(l,r)
                e=AND(eq('l',expected[2]),eq('t',expected[3])) if (name,product)==expected[:2] else 'false'
                p.add(AND(e,no(actual)) if missing else AND(actual,no(e)));out.append(p.run())
    return out

def projected():
    out=[]
    for name,left,right,vs in [('single_vs_pair',['i'],pair('j'),('i','j')),('single_vs_two_pairs',['i'],pair('j')+pair('t'),('i','j','t')),('negative_pair_vs_positive_pair',[],pair('j')+pair('t'),('j','t')),('negative_single_vs_positive_pair',[],['i']+pair('t'),('i','t')),('negative_pair_nonzero',[],pair('t'),('t',))]:
        p=Problem('projected_'+name,vs,[interval(v) for v in vs]);p.add(p.congruent(left,right));out.append(p.run())
    return out

def controls():
    # Both real coefficient cases, including a midpoint at an enormous dimension.
    cases=[(9,4,4,0,0,5),(8,4,4,1,4,0),(1000000,500000,500000,1,500000,0)]
    out=[high(True,control=c) for c in cases]
    # Deliberate collision in a small known case validates cyclic wrap.
    p=Problem('control_wrap',('t',),[eq('n',7),eq('t',6)])
    p.add(p.congruent(['t','t'],[0]));out.append(p.run('sat'))
    assert out==['sat']*len(cases+[(0,)])
    print('POSITIVE CONTROLS',len(out),'sat',flush=True)
    # Independently check ordinary modular arithmetic against a concrete
    # duplicate-carry implementation on all multisets of up to six positions.
    checks=0
    for n in range(7,13):
        mod=(1<<n)-1
        for m in range(7):
            for pos in combinations_with_replacement(range(n),m):
                a=list(pos)
                while len(set(a))<len(a):
                    p=next(x for x in a if a.count(x)>1);a.remove(p);a.remove(p);a.append((p+1)%n)
                assert len(a)<n and sum(1<<x for x in a)==sum(1<<x for x in pos)%mod
                checks+=1
    print('CONCRETE CARRY CHECKS',checks,'passed',flush=True)

if __name__=='__main__':
    print('Z3',lib.Z3_get_full_version().decode(),'; unbounded integer dimensions n>=7',flush=True)
    out=[high(False),high(True),high(True,True)]
    out+=low(46,[1,2,3,5],[('H',1,0),('A',1,1),('B',-1,1),('C',1,2),('E',-1,2)],('A',True,1,4))
    out+=low(21,[0,2,4],[('H',1,0),('C',1,2),('E',-1,2)],('C',True,0,3))
    out+=projected();print('SUMMARY',len(out),'queries;',out.count('unsat'),'unsat;',out.count('sat'),'sat;',out.count('unknown'),'unknown',flush=True)
    assert all(x=='unsat' for x in out)
    controls()
