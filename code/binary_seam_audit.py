"""Compare abstract ribbon fragments before any reduction and verify actual drawing incidences."""
from itertools import product
from math import atan2
from pathlib import Path
import sys
import binary_double_transfer as cuts
import binary_pairing as generator
from double_transfer import canonical


def same_cycle(left,right):
    return any(left==right[h:]+right[:h] for h in range(len(right)))


def drawing(g):
    pos,E,B,bends,_=generator.make_web(g,drawing=True)
    N={v:[] for v in pos}
    for (u,v) in E:
        N[u].append(v);N[v].append(u)
    for v in N:
        def angle(w):
            z=generator.edge(v,w);points=bends.get(z)
            p=pos[w] if not points else points[0 if v==z[0] else -1]
            dx=p[0]-pos[v][0];dy=p[1]-pos[v][1]
            assert dx*dx+dy*dy>0
            return atan2(dy,dx)
        N[v].sort(key=angle)
    C=cuts.polygon_web(g);nf=len(g.cells)
    def mapv(v):
        if v[0]=='h':return v[1:]
        return (nf+(1 if v[0]=='s' else 2),(v[1],'ab'[v[2]]))
    signs=set()
    for v,links in C.items():
        z=mapv(v);links=list(map(mapv,links));assert set(links)==set(N[z])
        if len(links)==3:
            assert same_cycle(links,N[z]) or same_cycle(links,N[z][::-1]);signs.add(same_cycle(links,N[z]))
    return signs


def run(max_len):
    gold=[canonical(*p) for p in cuts.single_parts(7)]
    G=dict(zip('LADR',gold));num=0;geometric=0
    original,original_c=generator.binary_word,cuts.binary_word
    try:
        for n in range(max_len+1):
            for bit in product('AD',repeat=n):
                word=''.join(bit);generator.binary_word=cuts.binary_word=lambda value:word
                g=generator.construct(4);parts=cuts.single_parts(4)
                got=[canonical(*p) for p in parts]
                assert got==[G[o] for o in 'L'+word+'R'], (word,[o for o,p,r in zip('L'+word+'R',got,[G[o] for o in 'L'+word+'R']) if p!=r])
                if n<=4:
                    signs=drawing(g)
                    assert len(signs)==1, (word,signs)
                    geometric+=1
                num+=1
    finally:generator.binary_word=original;cuts.binary_word=original_c
    print('All',num,'words with length at most',max_len,'match abstract raw ribbon tangles fixing every port. Exact plotted rotations all agree up to reflection in',geometric,'of',min(num,31),'samples.')


if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5)
