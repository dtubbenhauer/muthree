"""Compare the full Kuperberg bracket with the leaf-prism product for binary graphs.

Run from any directory. The other checker modules live alongside this one.
"""
from binary_pairing import construct, incidence, edge, edges_of
from check_flower_end import bracket, multiply, Q2, Q3


def power(a, n):
    p={0:1}
    for _ in range(n):p=multiply(p,a)
    return p


def prism(length):
    p=multiply(power(Q2,2),Q3)
    for k in range(4,length+1,2):
        p.update(multiply(power(Q2,k-2),Q3))
    return p


def prepare_q(g):
    cells,sides,rim=incidence(g)
    cycles=[[edge(u,v) for u,v in edges_of(c)] for c in [*cells,rim]]
    faces={}
    for i,cycle in enumerate(cycles):
        for e in cycle:faces.setdefault(e,[]).append(i)
    neighbor={}
    for i,cycle in enumerate(cycles):
        for j,e in enumerate(cycle):
            other,=set(faces[e])-{i}
            # Each face runs with the region to its left, even the outer face.
            neighbor[i,e]=[(i,cycle[j-1]),(other,e),(i,cycle[(j+1)%len(cycle)])]
    dart={(u,v):3*j+k for j,(u,vs) in enumerate(sorted(neighbor.items())) for k,v in enumerate(vs)}
    a=[-1]*len(dart)
    for (u,v),h in dart.items():a[h]=dart[v,u]
    assert all(a[j]==i for i,j in enumerate(a))
    return tuple(a)


def check(n):
    g=construct(n)
    actual=bracket(prepare_q(g))
    expected={0:1}
    for c in g.cells:expected=multiply(expected,prism(len(c)))
    quotient_den=power(multiply(Q2,Q3),len(g.cells)-1)
    assert multiply(actual,quotient_den)==expected,n
    print(f"n={n}, cell perimeters {list(map(len,g.cells))}, <Q> degrees "
          f"{min(actual)}..{max(actual)}, <Q>(1)={sum(actual.values())}, "
          f"{bracket.cache_info().currsize} exact reductions",flush=True)
    bracket.cache_clear()

if __name__=="__main__":
    for n in (6,13):
        check(n)
