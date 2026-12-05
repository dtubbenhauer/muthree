"""Sum standard tensor coordinates of a single flower chain by Tait colors.

Each reflection-free peeled vertex contributes a power of v determined by
the labels on its two juxtaposed lines, and each cup by its first label.
The three physical edges crossing a seam carry 27 possible pigment triples.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import permutations
from tensor_mass import build,border_data
from double_transfer import honeycomb,multiply

pigments=range(3)
perms=tuple(permutations(pigments))
def edge(a,b):return tuple(sorted((a,b)))

def weights(marks):
    g=build(marks);_,xy=honeycomb(marks)
    return graph_weights(g,xy)


def graph_weights(g,xy,anchor=None,anchor_sign=0):
    adj,bd=border_data(g)
    if anchor is not None:
        k=bd.index(anchor);bd=bd[k:]+bd[:k]
    sign={bd[0]:anchor_sign};todo=[bd[0]]
    while todo:
        x=todo.pop()
        for v in adj[x]:
            if v not in sign:sign[v]=1-sign[x];todo.append(v)
            assert sign[v]==1-sign[x]
    front=[(v,adj[v][0]) for v in bd]
    interior={v for v in adj if v[0]!='b'}
    factors={};cups=defaultdict(list)
    while front:
        choices=[]
        for j,((a,b),(c,d)) in enumerate(zip(front,front[1:])):
            if a==d and b==c:choices.append((-10**6,0,0,j,'cup'))
            if b==d and b in interior:choices.append((xy[b][0],xy[b][1],1,j,'y'))
        for j,(a,b) in enumerate(front):
            if b in interior:choices.append((xy[b][0],xy[b][1],2,j,'merge'))
        _,_,_,j,op=min(choices)
        a,b=front[j]
        if op=='cup':
            cups[edge(a,b)].append(sign[a])
            del front[j:j+2]
        elif op=='y':
            c=front[j+1][0]
            e,=set(adj[b])-{a,c}
            assert adj[b][(adj[b].index(a)+1)%3]==e
            factors[b]=(op,sign[a],edge(a,b),edge(c,b))
            front[j:j+2]=[(b,e)];interior.remove(b)
        else:
            k=adj[b].index(a);c,d=adj[b][(k+1)%3],adj[b][(k+2)%3]
            factors[b]=(op,sign[b],edge(c,b),edge(d,b))
            front[j:j+1]=[(b,c),(b,d)];interior.remove(b)
    return g,adj,xy,factors,cups,sign


def fragment(marks,left=None,right=None):
    g,adj,xy,factors,cups,sign=weights(marks)
    a=18*left+7 if left is not None else -10**15
    b=18*right+7 if right is not None else 10**15
    vertices={v for v in factors if a<xy[v][0]<b}
    def region(e):
        p=[xy[v][0] for v in e if v[0]!='b'];return a<min(p)<b
    unary={e:signs for e,signs in cups.items() if region(e)}
    all_edges=sorted({edge(v,u) for v in vertices for u in adj[v]})
    west=[];east=[]
    for e in all_edges:
        vs=[v for v in e if v not in vertices and v[0]!='b']
        if vs:
            v,=vs
            (west if xy[v][0]<=a else east).append(e)
    def height(e):return xy[e[0]][1]
    west=tuple(sorted(west,key=height));east=tuple(sorted(east,key=height))
    assert len(west)==3*(left is not None) and len(east)==3*(right is not None)
    return contract(vertices,all_edges,adj,xy,factors,unary,west,east)


def contract(vertices,all_edges,adj,xy,factors,unary,west,east,unbend=()):
    ids={e:i for i,e in enumerate(all_edges)}
    west=tuple(ids[e] for e in west);east=tuple(ids[e] for e in east)
    # Process vertices greedily along the rail, using a known edge at every step.
    order=[];known=set();todo=vertices.copy()
    while todo:
        def priority(v):
            es=[ids[edge(u,v)] for u in adj[v]]
            return (-sum(i in known for i in es),xy[v][0],xy[v][1])
        v=min(todo,key=priority)
        incs=[edge(u,v) for u in adj[v]]
        es=tuple(ids[e] for e in incs)
        op,sign,_,_=factors[v]
        il,ir=(incs.index(e) for e in factors[v][2:])
        old=[j for j,i in enumerate(es) if i in known]
        additions={}
        for var in perms:
            key=tuple(var[j] for j in old)
            li=var[il] if sign==0 else 2-var[il]
            ri=var[ir] if sign==0 else 2-var[ir]
            d=int(li>ri) if op=='y' else -int(li<ri)
            for h,(i,e) in enumerate(zip(es,incs)):
                if i not in known:
                    d+=sum(var[h] if sg==0 else 2-var[h] for sg in unary.get(e,()))
            additions.setdefault(key,[]).append((var,d))
        order.append((es,[es[j] for j in old],additions))
        known.update(es);todo.remove(v)
    state=[0]*len(all_edges);vals=defaultdict(Counter)
    def visit(k,d):
        if k==len(order):
            s=tuple(state[j] for j in west);t=tuple(state[j] for j in east)
            vals[s,t][d-sum((2-c if sg else c) for c,sg in zip(s,unbend))]+=1
            return
        es,old,options=order[k]
        key=tuple(state[i] for i in old)
        for colors,h in options.get(key,()):
            for i,c in zip(es,colors):state[i]=c
            visit(k+1,d+h)
    visit(0,0)
    return dict(vals)


def calc(parts):
    vals={():Counter({0:1})}
    for M in parts:
        out=defaultdict(Counter)
        for (s,t),f in M.items():
            if s in vals:out[t].update(multiply(vals[s],f))
        vals=out
    return vals[()]


def build_parts(n):
    if n==1:return [fragment('')]
    m='T'*(n-1)
    return [fragment(m,right=0)]+[fragment(m,left=h-1,right=h) for h in range(1,n-1)]+[fragment(m,left=n-2)]


def local_piece(marks,left=None,right=None):
    """Evaluate a rectangular tangle with three inputs, by bending those inputs.

    This construction touches a single end cap or doubled-free cell. Its
    composability is the tensor category gluing axiom, so it avoids assuming
    that peeling algorithms on growing diagrams eventually stabilize.
    """
    global_g=build(marks);global_adj,g_bd=border_data(global_g)
    _,xy=honeycomb(marks)
    sg={g_bd[0]:0};pending=[g_bd[0]]
    while pending:
        v=pending.pop()
        for w in global_adj[v]:
            if w not in sg:sg[w]=1-sg[v];pending.append(w)
    west=18*left+7 if left is not None else -10**8
    east=18*right+7 if right is not None else 10**8
    V={v for v in global_adj if v[0]!='b' and west<xy[v][0]<east}
    pts={v:xy[v] for v in V};edges=set();ports={'L':[],'R':[]}
    for v in V:
        for w in global_adj[v]:
            if w in V or w[0]=='b':
                edges.add(edge(v,w));pts[w]=xy[w]
            else:
                side='L' if xy[w][0]<=west else 'R'
                p=('b',('cut',side,xy[v][1]))
                pts[p]=(west if side=='L' else east,xy[v][1])
                edges.add(edge(v,p));ports[side].append((edge(v,p),p,sg[w]))
    for side in ports:ports[side].sort(key=lambda t:t[1][1][2])
    g={'pos':pts,'edges':edges}
    if ports['L']:
        _,base,gauge=ports['L'][0]
        # The three input duals must be the initial coordinates of
        # the bent invariant; the output order then matches the next cell.
        _,bd=border_data(g);h=bd.index(base);bd=bd[h:]+bd[:h]
        assert bd[:3]==[t[1] for t in ports['L']]
    else:
        base=g_bd[0];gauge=sg[base]
    _,adj,_,factors,unary,sign=graph_weights(g,pts,base,gauge)
    W=tuple(t[0] for t in ports['L']);E=tuple(t[0] for t in ports['R'])
    assert all(sign[p]==z for e,p,z in ports['L']+ports['R'])
    # The left dual outputs from the three concentric cups carry labels
    # c or 2-c according to sign; remove their three exponents.
    unbend=tuple(z for _,_,z in ports['L'])
    return contract(V,sorted(edges),adj,pts,factors,unary,W,E,unbend)


if __name__=='__main__':
    L=local_piece('T',right=0);M=local_piece('TT',left=0,right=1);R=local_piece('T',left=0)
    for n in range(2,9):
        P=calc([L]+[M]*(n-2)+[R])
        print(n,'local',min(P),P[0],P[1],flush=True)
        if n<=4:
            F=calc(build_parts(n)); assert P==F,(n,P,F)
        assert P[0]==2 and P[1]==169*3**(n-2)+9*n-2

def certified_count(save=None):
    """Check the first-order formula as a polynomial identity for every n."""
    from itertools import product
    import json
    from pathlib import Path
    S=tuple(product(range(3),repeat=3))
    s=(2,2,2,1,1,1,2,2,3,1,1,1,0,0,1,1,1,2,1,1,2,1,1,1,2,2,3)
    L=local_piece('T',right=0);M=local_piece('TT',left=0,right=1);R=local_piece('T',left=0)
    assert all(min(L[(),x])>=s[i] and min(R[x,()])+s[i]>=0 for i,x in enumerate(S))
    assert all(min(p)+s[S.index(x)]>=s[S.index(y)] for (x,y),p in M.items())
    l=tuple(L[(),z][s[i]] for i,z in enumerate(S))
    l1=tuple(L[(),z][s[i]+1] for i,z in enumerate(S))
    r=tuple(R[z,()][-s[i]] for i,z in enumerate(S))
    r1=tuple(R[z,()][1-s[i]] for i,z in enumerate(S))
    def mat(d):
        return [[M.get((x,y),{}).get(d+s[j]-s[i],0) for j,y in enumerate(S)] for i,x in enumerate(S)]
    C,D=mat(0),mat(1)
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    mul=lambda A,b:tuple(dot(row,b) for row in A)
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    add=lambda a,b:tuple(x+y for x,y in zip(a,b))
    assert mul(C,r)==r and dot(l,r)==2
    assert dot(l1,r)+dot(l,r1)==185
    g=add(sub(mul(C,r1),r1),mul(D,r))
    h=sub(mul(C,g),g)
    assert mul(C,h)==tuple(3*x for x in h)
    assert dot(l,g)==347 and dot(l,h)==676
    print('The single-cell 27-state transfer proves the all-n formula from the three right-vector identities.')
    if save:
        enc=lambda p:[[j,c] for j,c in sorted(p.items()) if c]
        output=dict(pigment_triples=S,
                    convention='Triple order bottom, middle, top. Left bent labels are pigments. All powers from these three bending cups have been removed.',
                    degree_potentials=s,left=[enc(L[(),x]) for x in S],
                    matrix=[[enc(M.get((x,y),{})) for y in S] for x in S],
                    right=[enc(R[x,()]) for x in S],g=g,h=h)
        Path(save).write_text(json.dumps(output,separators=(',',':'))+'\n')


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table',help='write the three full Laurent polynomial transfers to this JSON file')
    certified_count(parser.parse_args().table)
