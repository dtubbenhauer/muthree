"""Integral sl3 spider transfer for the doubled marked flower chain.

Ribbon graphs are encoded by a dart involution. Boundary darts 0,...,b-1
have valence one. The remaining darts occur in counterclockwise triples.
The same six port labels are used on either side of a transverse cut.
"""
from collections import Counter, defaultdict, deque
from functools import cmp_to_key, lru_cache
from itertools import product



DIRECTIONS = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))


def key(a,b):
    return tuple(sorted((a,b)))


def honeycomb(marks):
    """Before doubling, in the integer coordinates (18x/sqrt(3),18y)."""
    centers = {(i,i) for i in range(len(marks)+1)}
    around = lambda c:[(c[0]+dx,c[1]+dy) for dx,dy in DIRECTIONS]
    hc = lambda c:(9*(c[0]+c[1]),9*(c[1]-c[0]))
    faces = centers | {h for c in centers for h in around(c)}
    sides=defaultdict(set);xy={}
    for c in faces:
        adj=around(c)
        vs=[("v",tuple(sorted((c,adj[k-1],adj[k])))) for k in range(6)]
        for v in vs:
            xy[v]=tuple(sum(z)//3 for z in zip(*(hc(h) for h in v[1])))
        for v,w in zip(vs,vs[1:]+vs[:1]):
            sides[key(v,w)].add(c)
    for j,mark in enumerate(marks):
        h=(j,j+1) if mark=="T" else (j+1,j)
        e,=[e for e,fs in sides.items() if fs=={h}]
        del sides[e]
        u,v=e
        a,b=("s",h,0),("s",h,1)
        for k,w in enumerate((a,b),1):
            xy[w]=tuple(((3-k)*p+k*q)//3 for p,q in zip(xy[u],xy[v]))
        for edge in key(u,a),key(a,b),key(b,v):sides[edge]={h}
    incident=defaultdict(list)
    for e in sides:
        for v in e:incident[v].append(e)
    edges=set(sides)
    for v,es in incident.items():
        if len(es)==3:continue
        assert len(es)==2
        h,=set.union(*(sides[e] for e in es))
        if v[0]=="s":
            outside,=set(around(h))-faces
            direction=tuple(p-q for p,q in zip(hc(outside),hc(h)))
        else:
            direction=tuple(p-q for p,q in zip(xy[v],hc(h)))
        end=("b",v)
        xy[end]=tuple(p+d for p,d in zip(xy[v],direction))
        edges.add(key(v,end))
    return edges,xy


def angular_order(v,w):
    """Compare non-collinear rays by counterclockwise order using integers."""
    (x,y),_=v
    (u,t),_=w
    half=lambda a,b: 0 if b>0 or (b==0 and a>0) else 1
    first,second=half(x,y),half(u,t)
    if first != second:return first-second
    cross=x*t-y*u
    return (cross<0)-(cross>0)


def piece(marks,left=None,right=None):
    """Keep the strip between two seams indexed 0,1,...; None means an end."""
    edges,xy=honeycomb(marks)
    # At join j the three crossed edges are horizontal. The new vertices of
    # a marked exposed side have x=18j+8 and 18j+10; choose x=18j+7.
    west=18*left+7 if left is not None else -10**20
    east=18*right+7 if right is not None else 10**20
    edges_at=defaultdict(list)
    for e in edges:
        for v in e:
            if v[0]!="b":
                w=e[0] if e[1]==v else e[1]
                direction=tuple(p-q for p,q in zip(xy[w],xy[v]))
                edges_at[v].append((direction,e))
    selected={v for v in edges_at if west<xy[v][0]<east}
    b=6*((left is not None)+(right is not None))
    slots={}
    for j,v in enumerate(sorted(selected)):
        for side in (0,1):
            for h,(_,e) in enumerate(sorted(edges_at[v],key=cmp_to_key(angular_order), reverse=bool(side))):
                slots[side,v,e]=b+6*j+3*side+h
    a=[-1]*(b+len(slots)); outside=defaultdict(list)
    for (side,v,e),h in slots.items():
        w=e[0] if e[1]==v else e[1]
        if w[0]=="b":
            a[h]=slots[1-side,v,e]
        elif w in selected:
            a[h]=slots[side,w,e]
        else:
            cut=west if xy[w][0]<west else east
            assert xy[v][1]==xy[w][1]
            outside[cut].append((side, (1-2*side)*xy[v][1], h))
    assert sum(len(ports) for ports in outside.values())==b
    for i,(_,ports) in enumerate(sorted(outside.items())):
        assert len(ports)==6
        for j,(_,__,h) in enumerate(sorted(ports)):
            k=i*6+j
            a[k],a[h]=h,k
    assert all(a[j]==i for i,j in enumerate(a))
    return b,tuple(a)


def canonical(b,a):
    """Canonical dart names for the terminal open diagram, fixing port labels."""
    rename={i:i for i in range(b)}
    seen=set()
    def traverse(start):
        todo=deque([start])
        while todo:
            h=todo.popleft()
            if h in seen: continue
            seen.add(h)
            w=a[h]
            if w not in rename:
                first=b+3*((w-b)//3)
                d=b+(len(rename)-b)//3*3
                for j in range(3):
                    v=first+(w-first+j)%3
                    rename[v]=d+j
                    todo.append(v)
            todo.append(w)
    for j in range(b): traverse(j)
    assert len(seen)==sum(h>=0 for h in a), (b, len(seen),a)
    new=[-1]*len(rename)
    for h,k in rename.items(): new[k]=rename[a[h]]
    return tuple(new)


def small_face(b,a):
    remaining={i for i,x in enumerate(a) if x>=0}
    faces=[]
    while remaining:
        first=min(remaining)
        h=first; boundary=[]
        while h in remaining:
            remaining.remove(h)
            boundary.append(h)
            end=a[h]
            if end>=b:
                v=b+3*((end-b)//3)
                h=v+(end-v+1)%3
            else:
                h=end
        assert h==first
        if len(boundary) in (2,4) and all(h>=b for h in boundary):
            if len({(h-b)//3 for h in boundary})==len(boundary):
                faces.append(tuple(boundary))
    return min(faces,key=lambda f:(len(f),f)) if faces else None


def smooth(b,a,face,pairs):
    ext=[]; gone=set()
    for j,h in enumerate(face):
        t=b+3*((h-b)//3)
        ds={t,t+1,t+2}
        e,=ds-{h,a[face[j-1]]}
        ext.append(e);gone.update(ds)
    bond={}
    for j,k in pairs:
        bond[ext[j]]=ext[k];bond[ext[k]]=ext[j]
    new=list(a)
    for h in gone: new[h]=-1
    remaining=set(ext)
    for v in ext:
        start=a[v]
        if start in gone or v not in remaining: continue
        u=v
        while True:
            remaining.remove(u)
            u=bond[u];remaining.remove(u)
            if a[u] not in gone:break
            u=a[u]
        new[start]=a[u];new[a[u]]=start
    loops=0
    while remaining:
        loops+=1;u=next(iter(remaining))
        while u in remaining:
            remaining.remove(u);u=bond[u];remaining.remove(u);u=a[u]
    return tuple(new),loops


@lru_cache(maxsize=None)
def decompose(b,a):
    """Return maximal Laurent degree and coefficient of each reduced web."""
    face=small_face(b,a)
    if not face: return {canonical(b,a):(0,1)}
    if len(face)==2:
        branches=(((0,1),),);degree=1
    else:
        branches=(((0,1),(2,3)), ((0,3),(1,2)));degree=0
    out={}
    for pa in branches:
        s,loops=smooth(b,a,face,pa)
        for w,(h,c) in decompose(b,s).items():
            j=h+degree+2*loops
            old, count=out.get(w,(-float('inf'),0))
            if j>old: out[w]=j,c
            elif j==old: out[w]=j,count+c
    return out


def glue(b1,a1,b2,a2,k=6):
    """Identify last k ports of a1 to first k ports of a2; count isolated circles."""
    b=b1+b2-2*k
    # Build a graph in which each glued port pair becomes a bivalent node.
    key1=[("p",i) if i<b1-k else ("g",i-b1+k) if i<b1 else ("v",i-b1) for i in range(len(a1))]
    key2=[("g",i) if i<k else ("p",b1-k+i-k) if i<b2 else ("v",len(a1)-b1+i-b2) for i in range(len(a2))]
    adj=defaultdict(list)
    for a,keys in ((a1,key1),(a2,key2)):
        for i,j in enumerate(a):
            if i<j:
                u,v=keys[i],keys[j]
                adj[u].append(v);adj[v].append(u)
    n=b+len(a1)-b1+len(a2)-b2
    new=[-1]*n
    idx=lambda z:z[1] if z[0]=="p" else b+z[1]
    pending={z for z in adj if z[0]=="g"}
    for z in adj:
        if z[0]=="g": continue
        u=z;v=adj[z][0]
        while v[0]=="g":
            pending.discard(v)
            if adj[v][0]==u: w=adj[v][1]
            else: w=adj[v][0]
            u,v=v,w
        new[idx(z)]=idx(v)
    loops=0
    while pending:
        v=next(iter(pending))
        stack=[v];loops+=1
        while stack:
            v=stack.pop()
            if v not in pending:continue
            pending.remove(v);stack.extend(adj[v])
    assert all(new[j]==i for i,j in enumerate(new))
    return b,tuple(new),loops


def plug(w,fragment):
    b,a,c=glue(6,w,*fragment)
    return {v:(h+2*c,d) for v,(h,d) in decompose(b,a).items()}


def transfer():
    L=piece("T",right=0)
    assert L==piece("B",right=0)
    start=decompose(*L)
    inner={m:piece(m+"T",left=0,right=1) for m in "TB"}
    for m in "TB":
        assert inner[m]==piece(m+"B",left=0,right=1)
    cap={m:piece(m,left=0) for m in "TB"}
    seen=set(start); queue=list(start);M={};col={}
    while queue:
        s=queue.pop()
        for m in "TB":
            M[s,m]=plug(s,inner[m])
            for t in M[s,m]:
                if t not in seen:
                    queue.append(t);seen.add(t)
            col[s,m]=plug(s,cap[m])[()]
    states=sorted(seen,key=lambda w:(len(w),w))
    return states,start,M,col


def multiply(f,g):
    out=Counter()
    for i,x in f.items():
        for j,y in g.items():out[i+j]+=x*y
    return out


def add_copies(val,degree):
    """Multiply by [2] or [3] as a sum of shifted diagrams."""
    shifts=(1,-1) if degree==1 else (2,0,-2)
    out=Counter()
    for shift in shifts:
        out.update({k+shift:c for k,c in val.items()})
    return out


@lru_cache(maxsize=None)
def exact(b,a):
    """Keep full Laurent polynomials, for comparison with the degree table."""
    face=small_face(b,a)
    if not face:return {canonical(b,a):Counter({0:1})}
    if len(face)==2:
        branches=(((0,1),),)
    else:
        branches=(((0,1),(2,3)),((0,3),(1,2)))
    out=defaultdict(Counter)
    for pa in branches:
        new,loops=smooth(b,a,face,pa)
        for w,f in exact(b,new).items():
            value=add_copies(f,1) if len(face)==2 else f
            for _ in range(loops):value=add_copies(value,2)
            out[w].update(value)
    return out


def full_plug(w,frag):
    b,a,loops=glue(6,w,*frag)
    out={}
    for v,val in exact(b,a).items():
        for _ in range(loops):val=add_copies(val,2)
        out[v]=val
    return out


def full_transfer(states):
    left=exact(*piece("T",right=0))
    step,terminal={},{}
    for m in "TB":
        interior=piece(m+"T",left=0,right=1)
        right=piece(m,left=0)
        for w in states:
            step[w,m]=full_plug(w,interior)
            terminal[w,m]=full_plug(w,right)[()]
    return left,step,terminal


def evaluate(marks,L,T,R):
    if not marks:return exact(*piece(""))[()]
    row=L.copy()
    for m in marks[:-1]:
        nxt=defaultdict(Counter)
        for w,f in row.items():
            for v,g in T[w,m].items():nxt[v].update(multiply(f,g))
        row=nxt
    val=Counter()
    for w,f in row.items():val.update(multiply(f,R[w,marks[-1]]))
    return val


def verify():
    states,L,T,R=transfer()
    claimed_L=[5,4,4,6,3,3]
    loss=[[0,0,0,2,0,0],[2,2,2,4,2,2],[2,0,0,2,0,0],
          [2,0,0,0,0,0],[4,2,2,4,2,2],[4,2,2,4,2,2]]
    assert [L[w][0] for w in states]==claimed_L
    assert all(L[states[i]][1]==1 for i in (0,3))
    ref=[0,2,1,3,5,4]
    for i,w in enumerate(states):
        for j,v in enumerate(states):
            assert 6+claimed_L[j]-claimed_L[i]-T[w,'T'][v][0]==loss[i][j]
            assert T[w,'B'][v]==T[states[ref[i]],'T'][states[ref[j]]]
            if i==j and i in (0,3):
                assert all(T[w,m][v][1]==1 for m in "TB")
        assert R[w,'T'][0]==[13,12,12,12,11,11][i]
        assert R[w,'B']==R[states[ref[i]],'T']
        if i in (0,3): assert R[w,'T'][1]==1
    # A second pass keeps all Laurent coefficients. Compare with direct
    # closure *before cutting* for every marking through three flowers.
    A,B,C=full_transfer(states)
    for n in (1,2,3):
        for bits in product("TB",repeat=n-1):
            marks="".join(bits)
            pol=evaluate(marks,A,B,C)
            assert pol==exact(*piece(marks))[()]
            assert max(pol)==6*n+6 and pol[max(pol)]==2
            assert all(pol[j]==pol[-j] for j in pol)
    return A,B,C


def main():
    states,L,T,R=transfer()
    for i,w in enumerate(states): print(i,"V",(len(w)-6)//3,"ports",w[:6],"encoding",w)
    print("Initial", [L.get(w) for w in states])
    for m in "TB":
        print(m)
        for s in states: print([T[s,m].get(t) for t in states],"=>",R[s,m])
    print(decompose.cache_info())
    verify()
    print("Both half-degree tables and all full direct closures through n=3 agree.")


if __name__=="__main__": main()
