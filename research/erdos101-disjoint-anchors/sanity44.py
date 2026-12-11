"""Finite rational examples only. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from pathlib import Path
import json

P = [(F(i),F(0)) for i in range(1,5)]
def line(p,q):
    x,y=p
    u,v=q
    a,b,c=y-v,u-x,x*v-y*u
    scale=a or b
    return a/scale,b/scale,c/scale

def incident(l,p):
    a,b,c=l
    return a*p[0]+b*p[1]+c==0

def build(shared):
    rng=Random(4400+shared)
    def nonzero():
        return F(rng.randrange(1,1000),rng.randrange(1,100))
    A=[]
    supports=[]
    for i,(x,y) in enumerate(P):
        group=[]
        for pair in range(2):
            if shared and i==2 and pair==0:
                group.append(0)
                slope=A[0][1]/(A[0][0]-x)
                copies=1
            else:
                slope=nonzero()
                copies=2
            for _ in range(copies):
                t=nonzero()
                group.append(len(A))
                A.append((x+t,y+slope*t))
        supports.append(group)
    T=A+P
    assert len(set(T))==len(T)
    L={line(p,q) for p,q in combinations(T,2)}
    incidence={l:([i for i,p in enumerate(A) if incident(l,p)],
                  [i for i,p in enumerate(P) if incident(l,p)]) for l in L}
    anchor_lines={l:e for l,(a,e) in incidence.items() if len(a)>=2}
    max_a=max(len(a) for a,e in incidence.values())
    max_e=max(map(len,anchor_lines.values()))
    max_t=max(len(a)+len(e) for a,e in incidence.values())
    assert max_a==2 and max_e<=2 and max_t==4
    for i,(a,b,c,d) in enumerate(supports):
        lines={line(A[a],A[b]),line(A[c],A[d])}
        assert len(lines)==2 and all(incident(l,P[i]) for l in lines)
        assert lines=={l for l,e in anchor_lines.items() if i in e}
    conflicts=[(i,j,sorted(set(s)&set(t))) for (i,s),(j,t)
               in combinations(enumerate(supports),2) if set(s)&set(t)]
    assert conflicts==([(0,2,[0])] if shared else [])
    masks=[sum(1<<a for a in group) for group in supports]
    external_lines=[sum(1<<i for i in e) for a,e in incidence.values() if len(e)>=2]
    success=fixed=fixed_success=0
    for red in range(1<<len(A)):
        X=sum(1<<i for i,m in enumerate(masks) if red&m==m)
        Y=sum(1<<i for i,m in enumerate(masks) if red&m==0)
        ok=any((X&l).bit_count()==(Y&l).bit_count()==2 for l in external_lines)
        prescribed=(red&(masks[0]|masks[1])==masks[0]|masks[1]
                    and red&(masks[2]|masks[3])==0)
        success+=ok
        fixed+=prescribed
        fixed_success+=ok and prescribed
    assert (success,fixed,fixed_success)==((2,0,0) if shared else (6,1,1))
    return dict(anchors=[[str(x),str(y)] for x,y in A],supports_zero_based=supports,
                overlaps=conflicts,T_lines=len(L),anchor_lines=len(anchor_lines),
                max_anchors_per_line=max_a,max_external_per_anchor_line=max_e,
                max_T_per_line=max_t,external_lines=len(external_lines),
                colorings=1<<len(A),success=success,fixed=fixed,fixed_success=fixed_success)

report=dict(external=[[int(x),int(y)] for x,y in P],disjoint=build(False),shared=build(True))
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
for name in ('disjoint','shared'):
    print(name,{k:v for k,v in report[name].items() if k!='anchors'})
