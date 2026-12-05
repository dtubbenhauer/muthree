"""Double the full binary polygon web and cut across the four straight rails.

An inner horizontal gap has, in ascending order, bottom rim, bottom cell,
top cell, top rim. They are the only two-ended web segments crossing the
cut. The complete transfer is computed by actual Kuperberg relations.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import sys
from binary_pairing import construct, incidence, binary_word, edge, edges_of
from double_transfer import decompose,exact,glue,add_copies,multiply


def polygon_web(g):
    cells,_,rim=incidence(g)
    cycles=[[edge(u,v) for u,v in edges_of(c)] for c in [*cells,rim]]
    faces={}
    deg={}
    for i,cycle in enumerate(cycles):
        for e in cycle:
            faces.setdefault(e,[]).append(i)
            for v in e:deg.setdefault(v,set()).add(e)
    neigh={}
    for i,cycle in enumerate(cycles):
        for j,e in enumerate(cycle):
            other,=set(faces[e])-{i}
            neigh["h",i,e]=[("h",i,cycle[j-1]),("h",other,e),("h",i,cycle[(j+1)%len(cycle)])]
    out=len(cells)
    for j,v in enumerate(rim):
        if g.degree_out[v]!=len(deg[v])-1:continue
        prev=("h",out,cycles[out][j-1])
        nxt=("h",out,cycles[out][j])
        u,y=("s",v,0),("s",v,1)
        ub,yb=("b",v,0),("b",v,1)
        neigh[prev][neigh[prev].index(nxt)]=u
        neigh[nxt][neigh[nxt].index(prev)]=y
        neigh[u]=[prev,y,ub]
        neigh[y]=[u,nxt,yb]
        neigh[ub],neigh[yb]=[u],[y]
    return neigh



def events(g):
    words=g.operations
    counts=[len(h) for h in words.split('D')]
    def when(v):
        if v.startswith('end'):
            j,k=map(int,v[3:].split('-'))
            return -1 if j==0 else len(words)
        if v.startswith(('b','t')):
            j=int(v[1:])
            return -1 if j==0 else sum(counts[:j])+j-1
        if v.startswith(('T','B')):
            j=int(v[1:]);return sum(counts[:j+1])+j
        if v.startswith(('x','y')):
            j,k=map(int,v[1:].split('-'));return sum(counts[:j])+j+k
        if v.startswith('ear'):
            j,k,_=map(int,v[3:].split('-'));return sum(counts[:j])+j+k
        raise ValueError(v)
    times={v:when(v) for v in g.pos}
    assert all(-1<=h<=len(words) for h in times.values())
    return times


def fragment(value, first, last, west, east):
    g=construct(value)
    neighbors=polygon_web(g)
    outer=len(g.cells)
    times=events(g)
    def moment(v):
        if v[0]=='h':
            return max(times[t] for t in v[2])
        return times[v[1]]
    def row(v):
        if v[0]!='h':return None
        e=v[2]
        y=sum(g.pos[t][1] for t in e)
        if y==0:return None
        return (1 if v[1]!=outer else 0) if y<0 else (2 if v[1]!=outer else 3)
    boundaries=8*(west+east)
    inner=sorted(v for v,A in neighbors.items() if len(A)==3 and first<=moment(v)<=last)
    slots={}
    for j,v in enumerate(inner):
        for side in range(2):
            for i,w in enumerate(neighbors[v][::1 if side==0 else -1]):
                slots[side,v,w]=boundaries+6*j+3*side+i
    a=[-1]*(boundaries+len(slots));seen=set()
    def connect(x,y):
        assert a[x] in (-1,y) and a[y] in (-1,x),(x,y,a[x],a[y])
        a[x],a[y]=y,x
    def port(pos,k,side):
        offset=(8 if west else 0) if pos=='R' else 0
        return offset+(7-k if side else k)
    for v,A in neighbors.items():
        for w in A:
            if (w,v) in seen:continue
            seen.add((v,w))
            if len(A)==1 or len(neighbors[w])==1:
                u=v if len(A)==3 else w
                k=w if u==v else v
                if u in inner:connect(slots[0,u,k],slots[1,u,k])
                continue
            x,y=sorted((v,w),key=moment)
            i,j=moment(x),moment(y)
            k=row(x) if row(x) is not None else row(y)
            for side in range(2):
                if i<first<=j and west:
                    assert k is not None
                    if j<=last:connect(port('L',k,side),slots[side,y,x])
                    elif east:connect(port('L',k,side),port('R',k,side))
                    else:raise AssertionError()
                elif i<=last<j and east and i>=first:
                    assert k is not None
                    connect(slots[side,x,y],port('R',k,side))
                elif first<=i and j<=last:
                    connect(slots[side,x,y],slots[side,y,x])
    assert all(j>=0 and a[j]==i for i,j in enumerate(a)),(value,first,last,a[:boundaries])
    return boundaries,tuple(a)


def single_parts(n):
    ops=binary_word(n);m=len(ops)
    return [fragment(n,-1,-1,False,True)]+[fragment(n,i,i,True,True) for i in range(m)]+[fragment(n,m,m,True,False)]


def connect_state(state,frag,full=False):
    b,a,loops=glue(8,state,*frag,k=8)
    if full:
        out={}
        for z,c in exact(b,a).items():
            for _ in range(loops):c=add_copies(c,2)
            out[z]=c
        return out
    return {z:(d+2*loops,c) for z,(d,c) in decompose(b,a).items()}


@lru_cache()
def matrices():
    example=single_parts(7) # AD
    L,firstA,firstD,R=example
    start=decompose(*L)
    todo=list(start);seen=set(todo);M={};end={}
    while todo:
        s=todo.pop()
        for a,frag in (('A',firstA),('D',firstD)):
            M[s,a]=connect_state(s,frag)
            for z in M[s,a]:
                if z not in seen:seen.add(z);todo.append(z)
        end[s]=connect_state(s,R)[()]
    states=sorted(seen,key=lambda v:(len(v),v))
    return states,start,M,end


def validate_fragments():
    sample=single_parts(7)
    L,fa,fd,R=sample
    for n in (4,5,6,7,8,9,10,13,24,15):
        k=single_parts(n)
        assert decompose(*k[0])==decompose(*L)
        assert decompose(*k[-1])==decompose(*R)
        for z,a in zip(k[1:-1],binary_word(n)):
            assert decompose(*z)==decompose(*(fa if a=='A' else fd))
    print('Caps and A,D fragments are independent of neighbors in ten test words.',flush=True)


def norm(n,full=False):
    states,start,M,R=matrices()
    cur=start
    for a in binary_word(n):
        out={}
        for s,(d,c) in cur.items():
            for z,(e,b) in M[s,a].items():
                f,t=out.get(z,(-10**9,0))
                if f<d+e:out[z]=d+e,c*b
                elif f==d+e:out[z]=f,t+c*b
        cur=out
    maximum=max(d+R[s][0] for s,(d,c) in cur.items())
    cnt=sum(c*R[s][1] for s,(d,c) in cur.items() if d+R[s][0]==maximum)
    return maximum,cnt


# The first potential applies to prefixes, and the second to suffixes.
PREFIX = (4,4,4,6,3,3,-1,3,7,3,-1,3,3,2,6,0,4,6,0,2,3,3,1)
SUFFIX = (20,18,18,18,19,17,19,17,17,17,19,17,19,18,16,18,16,18,18,18,17,17,19)
CRITICAL = (0,3,8,17)
ARROWS = {'A':(0,3,3,0), 'D':(17,8,8,17)}
WEIGHT = {'A':10,'D':6}


def check_cert():
    from double_transfer import piece
    states,L,M,R=matrices()
    assert len(states)==23 and all(len(w)>=8 for w in states)
    assert tuple(i for i,(s,t) in enumerate(zip(PREFIX,SUFFIX)) if s+t==24)==CRITICAL
    assert all(s+t<=24 for s,t in zip(PREFIX,SUFFIX))
    for i,w in enumerate(states):
        assert L.get(w,(-1000,0))[0]<=PREFIX[i] and R[w][0]<=SUFFIX[i]
        for letter in 'AD':
            sharp=[]
            for z,(d,c) in M[w,letter].items():
                j=states.index(z)
                assert PREFIX[i]+d<=WEIGHT[letter]+PREFIX[j]
                assert d+SUFFIX[j]<=WEIGHT[letter]+SUFFIX[i]
                if i in CRITICAL and j in CRITICAL and PREFIX[i]+d==WEIGHT[letter]+PREFIX[j]:
                    sharp.append((j,c))
            if i in CRITICAL:
                assert sharp==[(ARROWS[letter][CRITICAL.index(i)],1)]
    assert [(i,L[states[i]][1]) for i in CRITICAL
            if states[i] in L and L[states[i]][0]==PREFIX[i]]==[(8,1),(17,1)]
    assert all(R[states[i]]==(SUFFIX[i],1) for i in CRITICAL)
    for n in range(4,1000):
        w=binary_word(n)
        assert norm(n)==(24+10*w.count('A')+6*w.count('D'),2)
    for n,marks in ((2,''),(3,'T')):
        f=exact(*piece(marks))[()]
        assert max(f)==6*n and f[6*n]==2
    print('Both cap inequalities, all leading matrix inequalities and the four critical arrows for each letter hold.')
    print('Direct one/two-flower doubles give degree and leading term (12,2) and (18,2).')


def dump_data(file):
    import json
    S,L,M,R=matrices()
    left,A,D,right=single_parts(7)
    def coefficients(f):
        return [[d,c] for d,c in sorted(f.items()) if c]
    def caps(tables):
        return {str(S.index(u)):coefficients(f) for u,f in tables.items()}
    lj=caps(exact(*left));mj={};rj={}
    for op,frag in [('A',A),('D',D)]:
        matrix={}
        for i,u in enumerate(S):
            vals=connect_state(u,frag,True)
            matrix[str(i)]=caps(vals)
            assert {z:(max(f),f[max(f)]) for z,f in vals.items()}==M[u,op]
        mj[op]=matrix
    for i,u in enumerate(S):
        f=connect_state(u,right,True)[()]
        assert (max(f),f[max(f)])==R[u]
        rj[str(i)]=coefficients(f)
    data=dict(format='Laurent polynomial encoded by ascending [exponent, coefficient] pairs; missing entries are zero',
              port_order=['bottom rim','bottom cell','top cell','top rim','reflected top rim',
                          'reflected top cell','reflected bottom cell','reflected bottom rim'],
              dart_convention='Boundary darts 0..7. Thereafter contiguous triples are trivalent vertices in positive cyclic order. The list is the edge involution.',
              states=S,prefix=PREFIX,suffix=SUFFIX,critical=CRITICAL,critical_targets=ARROWS,
              left=lj,matrix=mj,right=rj)
    Path(file).write_text(json.dumps(data,separators=(',',':'))+'\n')


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--table',help='write all entries as exact Laurent polynomials in JSON')
    p.add_argument('--verify-fragments',action='store_true',help='also compare ten multi-cell constructions')
    args=p.parse_args()
    if args.verify_fragments:validate_fragments()
    check_cert()
    if args.table:dump_data(args.table)
