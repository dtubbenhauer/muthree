"""Read the two flag labels directly from the signed web for a given integer.

Use cyclic edge orders and the bipartition, without angle sorting.  Among the
two cuts incident to the first leg of the left cap, choose the cut between
matching pairs. Reverse all boundary signs if necessary to minimize D.
"""
import argparse
from collections import deque

from binary_pairing import construct
from binary_double_transfer import polygon_web
from chain_flag_labels import get_table, inverse_rs, cuts as chain_cuts
from check_first_flags import tableaux_from_columns, length


def find_faces(adjacency):
    left_face, walks = {}, []
    for vertex, ordered_neighbors in adjacency.items():
        for neighbor in ordered_neighbors:
            if (vertex, neighbor) in left_face:
                continue
            a, b = vertex, neighbor
            walk = []
            while (a, b) not in left_face:
                left_face[a, b] = len(walks)
                walk.append((a, b))
                successors = adjacency[b]
                a, b = b, successors[(successors.index(a) - 1) % len(successors)]
            assert (a,b) == (vertex,neighbor)
            walks.append(walk)
    return left_face, walks


def disk(n):
    adjacency = polygon_web(construct(n))
    regions, walks = find_faces(adjacency)
    exterior, = [walk for walk in walks if any(v[0] == 'b' for v,w in walk)]
    # An aligned cut has no matching arc crossing it.
    leg = ('b', 'end0-0', 0)
    border = [v for v,w in exterior if v[0] == 'b']
    offset = border.index(leg)
    if border[offset-1][1] == leg[1]:
        offset = (offset-1) % len(border)
    first = border[offset]
    offset = next(i for i,(v,w) in enumerate(exterior) if v == first)
    exterior = exterior[offset:] + exterior[:offset]
    border = []
    for v,w in exterior:
        if v[0] == 'b':
            border.append(v)
        regions[v,w] = -len(border)
    assert len(border) == len(set(border))
    assert all(v[1] == w[1] for v,w in zip(border[::2],border[1::2]))
    dual = {f:set() for f in regions.values()}
    for (v,w), f in regions.items():
        dual[f].add(regions[w,v])
    innermost = -len(border)
    dist = {innermost:0}
    queue = deque(dist)
    while queue:
        f = queue.popleft()
        for other in dual[f] - dist.keys():
            dist[other] = dist[f]+1
            queue.append(other)
    depths = [dist[-((j-1) % len(border)+1)] for j in range(len(border))]
    color = {first:1}
    queue = deque(color)
    while queue:
        v = queue.popleft()
        for w in adjacency[v]:
            if w not in color:
                color[w] = 3-color[v]
                queue.append(w)
            assert color[w] != color[v]
    sign = [color[v] for v in border]
    pairs = len(border)//2
    if sum(sign[:pairs]) < (3*pairs+1)//2:
        sign = [3-i for i in sign]
    assert sum(sign[:pairs]) == (3*pairs+1)//2
    return sign,depths


def bruhat_leq(x,w):
    """Compare increasing rearrangements of corresponding prefixes."""
    a,b=[],[]
    from bisect import insort
    for u,v in zip(x,w):
        insort(a,u)
        insort(b,v)
        if any(i>j for i,j in zip(a,b)):
            return False
    return True


def flags(n):
    if n <= 3:
        assert n in (2,3)
        choices=(z for z in chain_cuts('T'*(n-2)) if z['aligned'])
        best=min(choices, key=lambda z:(len(z['upper']), z['cut'], z['flip']))
        return best['lower'], best['upper'], best['upper_shape']
    sign,depths=disk(n)
    r=len(sign)//2
    lower=get_table(sign,[j%2 for j in range(2*r)])
    upper=get_table(sign, depths)
    P,Q=tableaux_from_columns(upper, 2*r)
    w=inverse_rs(P,Q)
    x=inverse_rs(*tableaux_from_columns(lower,2*r))
    d=(3*r)//2
    expected=[a for j in range(0,d,3) for a in range(min(d,j+3),j,-1)]
    assert x==expected and len(w)==d and x!=w and bruhat_leq(x,w)
    assert len(P)<=3
    return x,w,list(map(len,P))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('values',nargs='*',type=int,default=[2,3,4,5,6,13])
    parser.add_argument('--full',action='store_true',help='print both permutations')
    args=parser.parse_args()
    for n in args.values:
        x,w,shape=flags(n)
        print(f'n={n}, D={len(x)}, lengths {length(x)},{length(w)}, shape {shape}')
        if args.full:print('x =',x,'\nw =',w)
