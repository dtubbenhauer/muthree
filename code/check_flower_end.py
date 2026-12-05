"""Compute the integral graded rank of End(W) by reducing the closed one-flower double."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import atan2

from check_colored_chain import build


def double_web(marks=""):
    web = build(marks)
    positions = web["pos"]
    edges_at = defaultdict(list)
    for e in web["edges"]:
        for v in e:
            if v[0] != "b":
                w = e[0] if e[1] == v else e[1]
                direction = tuple(b-a for a,b in zip(positions[v],positions[w]))
                edges_at[v].append((atan2(direction[1], direction[0]),e))
    # Rotation is clockwise on the reflected copy.
    slots = {}
    for j,(v,inc) in enumerate(sorted(edges_at.items())):
        for side in (0,1):
            for h,(_,e) in enumerate(sorted(inc,reverse=bool(side))):
                slots[side,v,e] = 6*j+3*side+h
    a = [-1]*len(slots)
    for (side,v,e),h in slots.items():
        w = e[0] if e[1]==v else e[1]
        a[h] = slots[1-side,v,e] if w[0]=="b" else slots[side,w,e]
    return tuple(a)


def choose_face(a):
    available = {i for i,x in enumerate(a) if x>=0}
    remaining = set(available)
    faces=[]
    while remaining:
        first=min(remaining)
        h=first
        boundary=[]
        while h in remaining:
            remaining.remove(h)
            boundary.append(h)
            edge_end=a[h]
            h=edge_end-edge_end%3+((edge_end%3+1)%3)
        assert h==first
        faces.append(tuple(boundary))
    # A disconnected closed planar cubic bipartite graph always has a
    # circle, a digon or a square. Closed circles are removed on creation.
    return min(faces,key=lambda f:(len(f),f))


def outside(face,a):
    # Face dart at vertex j and the reverse of the previous dart are
    # the two internal half-edges. Record the third, external half-edge.
    outward=[]
    for j,h in enumerate(face):
        others={h-h%3+i for i in range(3)}-{h,a[face[j-1]]}
        u,=others
        outward.append(u)
    assert len(set(x//3 for x in outward)) == len(face)
    return outward


def smooth(a,face,pairs):
    outward=outside(face,a)
    vanishing={h-h%3+i for h in outward for i in range(3)}
    recon={}
    for j,k in pairs:
        recon[outward[j]]=outward[k]
        recon[outward[k]]=outward[j]
    b=list(a)
    for h in vanishing:
        b[h]=-1
    remaining=set(outward)
    for h in outward:
        v=a[h]
        if v in vanishing or h not in remaining:
            continue
        start=v
        u=h
        while True:
            remaining.discard(u)
            u=recon[u]
            remaining.discard(u)
            if a[u] not in vanishing:
                v=a[u]
                break
            u=a[u]
        b[start]=v
        b[v]=start
    circles=0
    while remaining:
        circles+=1
        u=next(iter(remaining))
        while u in remaining:
            remaining.remove(u)
            u=recon[u]
            remaining.remove(u)
            u=a[u]
    return tuple(b),circles


def multiply(a,b):
    out=Counter()
    for x,v in a.items():
        for y,w in b.items():
            out[x+y]+=v*w
    return out


Q2={1:1,-1:1}
Q3={2:1,0:1,-2:1}


@lru_cache(maxsize=None)
def bracket(a):
    if all(x<0 for x in a):
        return Counter({0:1})
    face=choose_face(a)
    if len(face)==2:
        branches=(((0,1),),)
        factor=Q2
    else:
        assert len(face)==4
        branches=(((0,1),(2,3)),((0,3),(1,2)))
        factor={0:1}
    out=Counter()
    for branch in branches:
        b,circles=smooth(a,face,branch)
        val=multiply(bracket(b),factor)
        for _ in range(circles):
            val=multiply(val,Q3)
        out.update(val)
    return out


if __name__=="__main__":
    a=double_web()
    assert len(a)==3*48
    p=bracket(a)
    assert min(p)==-12 and max(p)==12 and p[-12]==2 and p[12]==2
    print("Coefficients of q^12 <W^* W>, in degrees 0,2,...,24:")
    print([p[j] for j in range(-12,13,2)])
    print("Memoized planar cubic diagrams:", bracket.cache_info().currsize)
