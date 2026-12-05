"""Direct standard tensor coordinates for the chain, without doubled tangles.

Peel a ribbon graph to cup, split and merge maps. Retain exactly the degrees
which can contribute through v^1. No KL polynomials or double brackets enter.
"""
from collections import Counter,defaultdict
from math import atan2
from check_colored_chain import build


def border_data(web):
    xy,adj=web['pos'],defaultdict(list)
    for a,b in web['edges']:
        adj[a].append(b);adj[b].append(a)
    for u,A in adj.items():
        x,y=xy[u]
        A.sort(key=lambda v:atan2(xy[v][1]-y,xy[v][0]-x))
    u=min((u for u in adj if u[0]=='b'),key=xy.get)
    start=(u,adj[u][0]);u,v=start
    bs=[]
    while True:
        if u[0]=='b': bs.append(u)
        u,v=v,adj[v][(adj[v].index(u)-1)%len(adj[v])]
        if (u,v)==start:break
    # The exterior walk turns right and therefore runs clockwise around
    # the nonempty diagram. Position along the top boundary runs clockwise.
    assert len(bs)==sum(u[0]=='b' for u in adj)
    area=sum(xy[a][0]*xy[b][1]-xy[a][1]*xy[b][0] for a,b in zip(bs,bs[1:]+bs[:1]))
    assert area<0
    return adj,bs


def peel(web):
    adj,border=border_data(web)
    front=[(b,adj[b][0]) for b in border]
    interior={v for v in adj if v[0]!='b'}
    inverse=[]
    while front:
        for j,((a,b),(c,d)) in enumerate(zip(front,front[1:])):
            if a==d and b==c:
                inverse.append(('cup',j))
                del front[j:j+2]
                break
            if b==d and b in interior:
                e,=set(adj[b])-{a,c}
                # Reading the horizontal output pair left to right.
                assert adj[b][(adj[b].index(a)+1)%3]==e,(a,b,c,e)
                inverse.append(('y',j))
                front[j:j+2]=[(b,e)]
                interior.remove(b)
                break
        else:
            def available(j):
                a,b=front[j]
                t=adj[b].index(a)
                c,d=adj[b][(t+1)%3],adj[b][(t+2)%3]
                return int(j>0 and front[j-1][1]==c)+int(j+1<len(front) and front[j+1][1]==d)
            j=max((j for j,(_,b) in enumerate(front) if b in interior),key=available)
            a,b=front[j]
            t=adj[b].index(a)
            c,d=adj[b][(t+1)%3],adj[b][(t+2)%3]
            inverse.append(('merge',j))
            front[j:j+1]=[(b,c),(b,d)]
            interior.remove(b)
    assert not interior
    gray=[web['gray'][b[1]] for b in border]
    cup_inverse=[]
    while gray:
        j=next(j for j in range(len(gray)-1) if gray[j]==gray[j+1])
        cup_inverse.append(('cup',j))
        del gray[j:j+2]
    return inverse[::-1],cup_inverse[::-1],border


def coordinates(word,cutoff=1,verbose=False):
    # If a remaining merge is encountered, a term may lose at most one.
    left=sum(op=='merge' for op,_ in word)
    data={('',0):1}
    nu={'01':'0','02':'1','12':'2'}
    co={c:w for w,c in nu.items()}
    for op,j in word:
        out=defaultdict(int)
        if op=='merge':left-=1
        for (w,d),count in data.items():
            if op=='cup':
                for color,pair in enumerate(('02','11','20')):
                    if d+color<=cutoff+left:
                        out[w[:j]+pair+w[j:],d+color]+=count
            elif op=='y':
                pair=co[w[j]]
                for inc,p in enumerate((pair,pair[::-1])):
                    if d+inc<=cutoff+left:
                        out[w[:j]+p+w[j+1:],d+inc]+=count
            else:
                assert op=='merge'
                a,b=w[j:j+2]
                if a==b:continue
                k=d-int(a<b)
                if k<=cutoff+left:
                    out[w[:j]+nu[''.join(sorted((a,b)))]+w[j+2:],k]+=count
        data=out
        if verbose: print(op,j,len(data),flush=True)
    return Counter(data)


def compile_allplus(web,front,ops):
    adj,_=border_data(web)
    color={front[0]:0}
    todo=[front[0]]
    while todo:
        v=todo.pop()
        for u in adj[v]:
            if u not in color:color[u]=1-color[v];todo.append(u)
            assert color[u]!=color[v]
    offset=0
    augmented=ops.copy()
    for j,v in enumerate(front):
        if color[v]:
            augmented.append(('y',j+offset))
            offset+=1
    assert offset*2==len(front)
    return augmented


def run(marks):
    g=build(marks)
    W,R,b=peel(g)
    def coords(word):
        return coordinates(compile_allplus(g,b,word))
    raw=coords(W);low=coords(R)
    raw.subtract(low)
    assert min(k for (s,k),x in raw.items() if x)==0
    leading=[s for (s,k),c in raw.items() if c and k==0]
    assert len(leading)==1 and raw[leading[0],0]==1
    critical=Counter(c for (_,k),c in raw.items() if k==1 and c)
    assert all(c>0 for c in critical)
    N=len(leading[0])//3
    assert all([s.count(z) for z in '012']==[N]*3 for (s,k),c in raw.items() if c)
    mass=sum(c*c*f for c,f in critical.items())
    n=1+len(marks)
    if set(marks)<={'T'}:assert mass==(66 if n==1 else 169*3**(n-2)+9*n-2)
    print('marks',repr(marks),'word',len(W),'max merges',sum(t=='merge' for t,_ in W),
          'leading',leading[0].translate(str.maketrans('012','ABC')),
          'mu frequencies',sorted(critical.items()),'sum of squares',mass,flush=True)
    return raw


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('marks',nargs='*',default=['','T'])
    for m in p.parse_args().marks:run(m)
