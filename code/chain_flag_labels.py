"""Read the actual flag labels of an original flower chain.

Walk the face incident to the leaves to order the boundary. Cutting that
face into sectors along the boundary circle gives the disk face dual used
for depths. Only the rotation order of half-edges *at their common vertex*
uses drawing coordinates. A wide chain need not be star-shaped.
"""
import argparse
from bisect import bisect_left
from collections import Counter, deque
from itertools import product
from math import atan2

from check_first_flags import tableaux_from_columns, row_insertion, length, ranks

from check_colored_chain import build


def disk(graph):
    pos, edges=graph['pos'],list(graph['edges'])
    adjacency={v:[] for v in pos}
    for a,b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    for v,A in adjacency.items():
        x,y=pos[v]
        A.sort(key=lambda u:atan2(pos[u][1]-y,pos[u][0]-x))
    faces={}
    walks=[]
    for v,A in adjacency.items():
        for u in A:
            if (v,u) in faces:
                continue
            n=len(walks)
            a,b=v,u
            walk=[]
            while (a,b) not in faces:
                faces[a,b]=n
                walk.append((a,b))
                B=adjacency[b]
                a,b=b,B[(B.index(a)-1)%len(B)]
            assert (a,b)==(v,u)
            walks.append(walk)
    outer, = [walk for walk in walks if any(a[0]=='b' for a,b in walk)]
    anchor=min((i for i,(a,b) in enumerate(outer) if a[0]=='b'),
               key=lambda i:pos[outer[i][0]])
    outer=outer[anchor:]+outer[:anchor]
    border=[]
    for a,b in outer:
        if a[0]=='b':
            border.append(a)
        faces[a,b]=-len(border)
    assert len(border)==len(set(border))==len(graph['gray'])
    dual={f:set() for f in faces.values()}
    for a,b in edges:
        A,B=faces[a,b],faces[b,a]
        dual[A].add(B)
        dual[B].add(A)
    # The segment leaving border[i] towards border[i+1] is sector -(i+1).
    color={border[0]:1}
    todo=[border[0]]
    while todo:
        v=todo.pop()
        for u in adjacency[v]:
            if u not in color:
                color[u]=3-color[v]
                todo.append(u)
            assert color[u]!=color[v]
    return border,[color[v] for v in border],dual


def inverse_rs(P,Q):
    p=[row.copy() for row in P]
    entries=sorted(((val,i,j) for i,row in enumerate(Q)
                    for j,val in enumerate(row)),reverse=True)
    out=[]
    for k,i,j in entries:
        assert j==len(p[i])-1
        x=p[i].pop()
        for row in p[i-1::-1] if i else ():
            h=bisect_left(row,x)-1
            assert h>=0
            row[h],x=x,row[h]
        out.append(x)
    w=out[::-1]
    assert row_insertion(w)==(P,Q)
    return w


def get_table(sign,profile):
    cols=[[],[],[]]
    for i,s in enumerate(sign):
        delta=profile[(i+1)%len(sign)]-profile[i]
        assert abs(delta)<=1
        targets=[1-delta] if s==1 else [c for c in range(3) if c!=1+delta]
        for c in targets:
            cols[c].append(i+1)
    assert len(set(map(len,cols)))==1
    table=list(zip(*cols))
    assert all(a<=b<=c for a,b,c in table)
    return table


def cuts(marks):
    graph=build(marks)
    border,sign,dual=disk(graph)
    n=len(border)
    gray=[graph['gray'][v[1]] for v in border]
    assert len(set(gray))==n//2
    for cut in range(n):
        order=list(range(cut,n))+list(range(cut))
        sectors=[-((i-1)%n+1) for i in order]
        dist={sectors[0]:0}
        todo=deque(dist)
        while todo:
            f=todo.popleft()
            for g in dual[f]-dist.keys():
                dist[g]=1+dist[f]
                todo.append(g)
        W=[dist[f] for f in sectors]
        pairs={}
        for j,i in enumerate(order):
            pairs.setdefault(gray[i],[]).append(j)
        R=[sum(a<j<=b for a,b in pairs.values()) for j in range(n)]
        for flip in range(2):
            s=[3-sign[i] if flip else sign[i] for i in order]
            WT,RT=get_table(s,W),get_table(s,R)
            wp,wq=tableaux_from_columns(WT,n)
            xp,xq=tableaux_from_columns(RT,n)
            w,x=inverse_rs(wp,wq),inverse_rs(xp,xq)
            assert len(w)==len(x)==3*(n//2)-sum(s[:n//2])
            assert [len(t) for t in wp]==[len(t) for t in wq]
            assert len(wp)<=3
            D=len(w)
            assert x!=w and all(ranks(w,i,j)<=ranks(x,i,j) for i in range(1,D+1)
                                 for j in range(1,D+1))
            is_aligned=(gray[cut]!=gray[(cut-1)%n])
            if is_aligned:
                expected=[v for k in range(0,D,3) for v in range(min(D,k+3),k,-1)]
                assert x==expected
            yield dict(marks=marks,cut=cut,flip=flip,aligned=is_aligned,sign=s,
                       upper=w,lower=x,upper_shape=list(map(len,wp)),lengths=(length(x),length(w)),
                       web_depth=W,reduction_depth=R)


def summarize(max_flowers):
    for n in range(1,max_flowers+1):
        counts=Counter()
        for marks in product('TB',repeat=n-1):
            stats=list(cuts(''.join(marks)))
            least=min(len(rec['upper_shape']) for rec in stats)
            D=min(len(rec['upper']) for rec in stats if len(rec['upper_shape'])==least)
            counts[least,D]+=1
        print(n,dict(sorted(counts.items())))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--through',type=int,default=3)
    ap.add_argument('--marks',default=None,help='show a single chain, e.g. TBT')
    opt=ap.parse_args()
    if opt.marks is None:
        summarize(opt.through)
    else:
        choices=list(cuts(opt.marks))
        best=min(choices,key=lambda z:(len(z['upper_shape']),len(z['upper']),z['cut'],z['flip']))
        print(best)
