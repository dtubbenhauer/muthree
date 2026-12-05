"""Independently reduce the two actual transfer fragments, checking every table entry.

This uses the archived port labeling and cyclic dart ordering, with graph-component
smoothing, alternate face order, and an independent two-span glue operation.
Run from this directory or pass --table. No third-party packages needed.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse, json, sys
import binary_double_transfer as cut
from double_transfer import canonical


def splice(vert_count, b, invol, joins, deleted):
    # Classify components of the finite undirected graph of edge-mates and
    # pairings across the surgery. Isolated circles have zero surviving nodes.
    # Surviving endpoints of a component with two nodes inherit one edge.
    rem=sorted(i for i in range(len(invol)) if i not in deleted and invol[i]>=0)
    ren={h:i for i,h in enumerate(rem)}
    remaining=set(ren)|set(joins)
    a=[-1]*len(ren); circles=0
    while remaining:
        j=next(iter(remaining)); seen=set(); active=[j]
        while active:
            h=active.pop()
            if h in seen: continue
            seen.add(h); active.append(invol[h]);
            if h in joins:active.append(joins[h])
        remaining-=seen
        ends=[ren[h] for h in seen if h in ren]
        if not ends: circles+=1
        else:
            x,y=ends;a[x]=y;a[y]=x
    assert len(a)==b+3*vert_count and all(a[t]==h for h,t in enumerate(a))
    return tuple(a),circles


def glue(n,a,m,bb,k=8):
    # Here r=number of initial boundary nodes not consumed in the western piece.
    r=n-k; s=m-k; b=r+s; nv=(len(a)-n)//3; mv=(len(bb)-m)//3
    iA=list(range(r))+list(range(b+3*(nv+mv),b+3*(nv+mv)+k))+list(range(b,b+3*nv))
    iB=list(range(b+3*(nv+mv)+k,b+3*(nv+mv)+2*k))+list(range(r,b))+list(range(b+3*nv,b+3*(nv+mv)))
    combined=[-1]*(len(a)+len(bb))
    for arr,rename in ((a,iA),(bb,iB)):
        for j,t in enumerate(arr):combined[rename[j]]=rename[t]
    conn={}
    for x,y in zip(iA[r:n],iB[:k]):conn[x]=y;conn[y]=x
    val,c=splice(nv+mv,b,combined,conn,set(conn))
    return b,val,c


def nextdart(b,h):
    return h if h<b else b+3*((h-b)//3)+(h-b+1)%3


def face(b,a):
    todo=set(range(len(a))); good=[]
    while todo:
        j=next(iter(todo)); h=j; walk=[]
        while h in todo:
            todo.remove(h);walk.append(h);h=nextdart(b,a[h])
        assert h==j
        if len(walk) in (2,4) and all(h>=b for h in walk):
            nodes={((u-b)//3) for u in walk}
            if len(nodes)==len(walk):good.append(walk)
    return min(good,key=lambda z:(len(z),-max(z))) if good else None


def reduce_face(b,a,walk,variant):
    total=len(a);nv=(total-b)//3;del_vertices=set();ext=[]
    for i,h in enumerate(walk):
        vertex={h,nextdart(b,h),nextdart(b,nextdart(b,h))};del_vertices.update(vertex)
        x,=vertex.difference({h,a[walk[i-1]]});ext.append(x)
    joins={}
    for x,y in variant:
        i,j=ext[x],ext[y];joins[i]=j;joins[j]=i
    return splice(nv-len(walk),b,a,joins,del_vertices)


def mult_q(p,d):
    out=Counter()
    for e,c in p.items():
        for j in range(-d,d+1,2):out[e+j]+=c
    return out


@lru_cache(maxsize=50000)
def reduce(b,a):
    f=face(b,a)
    if not f:return {canonical(b,a):Counter({0:1})}
    choices=(((0,1),),) if len(f)==2 else (((0,3),(1,2)),((0,1),(2,3)))
    out=defaultdict(Counter)
    for links in choices:
        v,c=reduce_face(b,a,f,links)
        for end,poly in reduce(b,v).items():
            z=mult_q(poly,1) if len(f)==2 else poly
            for _ in range(c):z=mult_q(z,2)
            out[end].update(z)
    return out


def apply(state,part):
    b,a,c=glue(8,state,*part)
    ans={}
    for z,p in reduce(b,a).items():
        for _ in range(c):p=mult_q(p,2)
        ans[z]=p
    return ans


def verify_all(data):
    states=list(map(tuple,data['states'])); L,A,D,R=cut.single_parts(7)
    def expected(entries):
        return {states[int(j)]:Counter(dict(p)) for j,p in entries.items()}
    assert reduce(*L)==expected(data['left'])
    for j,w in enumerate(states):
        for op,part in [('A',A),('D',D)]:
            assert apply(w,part)==expected(data['matrix'][op][str(j)]),(j,op)
        assert apply(w,R)=={():Counter(dict(data['right'][str(j)]))},j
    print('Verified every complete Laurent entry for two matrices and both caps;',reduce.cache_info(),flush=True)


def potentials(data):
    def degree(p):return max(k for k,m in p if m)
    n=len(data['states']); alphabet={'A':10,'D':6};
    l={int(i):degree(p) for i,p in data['left'].items()}; r=[degree(data['right'][str(i)]) for i in range(n)]
    arrows=[(int(i),int(j),degree(p)-alphabet[op],dict(p)[degree(p)],op) for op,M in data['matrix'].items() for i,row in M.items() for j,p in row.items()]
    P=[l.get(i,-10**6) for i in range(n)];S=r[:]
    for _ in range(n+1):
        pp=P[:];ss=S[:]
        for i,j,a,c,op in arrows:
            pp[j]=max(pp[j],P[i]+a);ss[i]=max(ss[i],S[j]+a)
        if (pp,ss)==(P,S):break
        P,S=pp,ss
    else:raise Exception('positive cycle')
    assert P==data['prefix'] and S==data['suffix']
    k=max(x+y for x,y in zip(P,S));live=[i for i in range(n) if P[i]+S[i]==k]
    v=[(i,j,c,op) for i,j,a,c,op in arrows if P[i]+a+S[j]==k]
    for i in live:
        for op in alphabet:
            dest,c=next((t,c) for h,t,c,oo in v if i==h and oo==op)
            assert sum(1 for h,t,c,oo in v if i==h and oo==op)==1 and c==1
            assert dest==data['critical_targets'][op][live.index(i)]
    assert sum(dict(data['left'][str(i)])[l[i]] for i in l if l[i]+S[i]==k)==2
    assert all(r[i]==S[i] and dict(data['right'][str(i)])[r[i]]==1 for i in live)
    print('Independent forward/backward relaxation: base',k,'tight states',live,'top count 2 for each word.')


if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('--table',default=Path(__file__).with_name('binary-double-tables.json'));options=arg.parse_args()
    data=json.loads(Path(options.table).read_text());potentials(data);verify_all(data)
