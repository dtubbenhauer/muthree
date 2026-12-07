"""Build a planar red graph of logarithmic size with a prescribed full pairing.

No packages required. The orientation checker branches on actual edges with
prescribed outdegrees and does not use the two-state formula. The constructor
also builds the primal sl3 web, its cyclic face lists, and the pigment witness.
"""
import argparse
import math
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from pathlib import Path


def edges_of(cycle):
    return list(zip(cycle, cycle[1:] + cycle[:1]))


def edge(a, b):
    return tuple(sorted((a, b)))


@dataclass
class Dissection:
    pos: dict
    cells: list
    degree_out: dict
    operations: str


def binary_word(n):
    """Row (2,1); A doubles its first entry; D adds its second entry."""
    bits = bin(n - 2)[2:]
    assert n >= 4 and len(bits) >= 2
    return ("D" if bits[1] == "1" else "") + "".join(
        "AD" if b == "1" else "A" for b in bits[2:])


def construct(n):
    if n < 4:
        raise ValueError("Use the single ring and the theta graph for 2 and 3.")
    ops = binary_word(n)
    gaps = [len(run) for run in ops.split("D")]
    pos, cells, prescriptions = {}, [], {}

    def vertex(name, x, y, prescribed=None):
        assert name not in pos
        pos[name] = (x, y)
        if prescribed is not None:
            prescriptions[name] = prescribed
        return name

    xs = [0.]
    for h in gaps:
        xs.append(xs[-1] + 2.25 + 2.6 * h)
    top = [vertex(f"t{i}", x, .85, 1) for i,x in enumerate(xs)]
    bot = [vertex(f"b{i}", x, -.85, 2) for i,x in enumerate(xs)]
    for j, side in [(0, -1), (len(xs)-1, 1)]:
        outer = [vertex(f"end{j}-{k}", xs[j]+side*dx, y)
                 for k,(dx,y) in enumerate(((.85,1.22),(1.68,.57),(1.68,-.57),(.85,-1.22)))]
        cells.append([top[j], *outer, bot[j]])
    for j, h in enumerate(gaps):
        path = [top[j]]
        for k in range(h):
            x = xs[j] + .75 + 2.6 * k
            a = vertex(f"x{j}-{k}", x, 1.22, 2)
            b = vertex(f"y{j}-{k}", x+1.02, 1.22, 1)
            outer = [vertex(f"ear{j}-{k}-{u}", x+dx, 1.22+dy)
                     for u,(dx,dy) in enumerate(((-.06,.72),(.22,1.11),(.80,1.11),(1.08,.72)))]
            cells.append([a, *outer, b])
            path.extend((a,b))
        t = vertex(f"T{j}", xs[j+1]-.80, 1.30)
        b = vertex(f"B{j}", (xs[j]+xs[j+1])/2, -1.30)
        cells.append([*path,t,top[j+1],bot[j+1],b,bot[j]])
    degree = defaultdict(set)
    for cycle in cells:
        for v,w in edges_of(cycle):
            degree[v].add(w)
            degree[w].add(v)
    out = {v: prescriptions.get(v,1) for v in degree}
    assert all((len(degree[v]),out[v]) in ((2,1),(3,1),(3,2)) for v in out)
    assert all(len(c)>=6 and len(c)%2==0 for c in cells)
    return Dissection(pos,cells,out,ops)


def signed_area(cycle,pos):
    return sum(pos[u][0]*pos[v][1]-pos[u][1]*pos[v][0] for u,v in edges_of(cycle))/2


def incidence(graph):
    cells = [c if signed_area(c,graph.pos)>0 else list(reversed(c)) for c in graph.cells]
    sides = defaultdict(list)
    for i,c in enumerate(cells):
        for v,w in edges_of(c):
            sides[edge(v,w)].append(i)
    boundary_edges = {e for e,adj in sides.items() if len(adj)==1}
    assert all(1 <= len(adj) <= 2 for adj in sides.values())
    # The outer face runs clockwise with the unbounded region on the left.
    outward = {v:u for c in cells for u,v in edges_of(c) if edge(u,v) in boundary_edges}
    first = min(outward)
    rim = [first]
    while outward[rim[-1]] != first:
        rim.append(outward[rim[-1]])
        assert len(rim)<=len(outward)
    assert set(rim)==set(graph.pos)
    return cells,sides,rim


def pigment(graph,sides):
    adjacent=defaultdict(list)
    for v,w in sides:
        adjacent[v].append(w)
        adjacent[w].append(v)
    first=next(iter(adjacent))
    color={first:0}
    todo=deque([first])
    while todo:
        v=todo.popleft()
        for w in adjacent[v]:
            if w not in color:
                color[w]=1-color[v]
                todo.append(w)
            assert color[w]!=color[v]
    return color,adjacent


def make_web(graph, drawing=False):
    """Truncate the dual, subdivide the exterior corners and attach gray legs."""
    cells,sides,rim=incidence(graph)
    color,adjacent=pigment(graph,sides)
    complete=cells+[rim]
    outer=len(cells)
    positions={}
    colors={}
    hubs={}
    for i,c in enumerate(complete):
        if i!=outer:
            cx,cy=(sum(graph.pos[u][j] for u in c)/len(c) for j in (0,1))
        for v,w in edges_of(c):
            e=edge(v,w)
            u=(i,e)
            x=(graph.pos[v][0]+graph.pos[w][0])/2
            y=(graph.pos[v][1]+graph.pos[w][1])/2
            if i!=outer:
                # Move towards the interior from the midpoint of this side.
                positions[u]=(.64*x+.36*cx,.64*y+.36*cy)
            else:
                dx=graph.pos[w][0]-graph.pos[v][0]
                dy=graph.pos[w][1]-graph.pos[v][1]
                length=math.hypot(dx,dy)
                positions[u]=(x-.22*dy/length,y+.22*dx/length)
            hubs.setdefault(e,[]).append(u)
    bends, polygons = {}, defaultdict(list)
    for e,(u,v) in hubs.items():
        colors[edge(u,v)]=2
        for red_vertex in e:
            polygons[red_vertex].append(edge(u,v))
    boundary={}
    for i,c in enumerate(complete):
        for k,v in enumerate(c):
            prev=(i,edge(c[k-1],v))
            nex=(i,edge(v,c[(k+1)%len(c)]))
            def link(a,b,col,waypoints=()):
                k=edge(a,b)
                colors[k]=col
                polygons[v].append(k)
                if waypoints:
                    bends[k]=tuple(waypoints) if k[0]==a else tuple(reversed(waypoints))
            if i!=outer:
                link(prev,nex,color[v])
                continue
            def normal(u,w):
                dx,dy=(graph.pos[w][j]-graph.pos[u][j] for j in (0,1))
                length=math.hypot(dx,dy)
                return -dy/length, dx/length
            n1=normal(c[k-1],v)
            n2=normal(v,c[(k+1)%len(c)])
            scale=.22/(1+sum(a*b for a,b in zip(n1,n2)))
            corner=tuple(z+scale*(a+b) for z,a,b in zip(graph.pos[v],n1,n2))
            if graph.degree_out[v]==len(adjacent[v])-1:
                a,b=(outer+1,(v,"a")),(outer+1,(v,"b"))
                outward=tuple(x+y for x,y in zip(n1,n2))
                size=math.hypot(*outward)
                nrm=tuple(x/size for x in outward)
                for z,nbr in [(a,prev),(b,nex)]:
                    depart=tuple(u-w for u,w in zip(positions[nbr],corner))
                    gap=math.hypot(*depart)
                    toward=min(.18/gap,.40)
                    positions[z]=tuple(u+toward*d for u,d in zip(corner,depart))
                    end=(outer+2,z[1])
                    positions[end]=tuple(u+.21*d for u,d in zip(positions[z],nrm))
                    colors[edge(z,end)]=2
                    boundary[end]=v
                link(prev,a,color[v])
                link(a,b,1-color[v],[corner])
                link(b,nex,color[v])
            else:
                link(prev,nex,color[v],[corner])
    inc=defaultdict(list)
    for e,k in colors.items():
        for v in e: inc[v].append(k)
    assert all(sorted(cs)==([2] if v in boundary else [0,1,2]) for v,cs in inc.items())
    assert all(c==2 for c in Counter(boundary.values()).values())
    b=len(boundary)
    f=len(cells)
    assert b==2*(len(rim)-f+1)
    assert sum(map(len,cells))==len(rim)+2*(f-1)
    # In the mixed closure this certifies the highest bracket degree predicted
    # by the leaf-prism reduction. It also tests the exact number of new legs.
    assert b==b//2+3+sum(len(c)-3 for c in cells)
    assert b==24+10*graph.operations.count("A")+6*graph.operations.count("D")
    if drawing:
        return positions,colors,boundary,bends,polygons
    return positions,colors,boundary


def orientation_count(graph):
    """Enumerate fitting orientations by forced-edge propagation."""
    _,sides,_=incidence(graph)
    edges=list(sides)
    labels=list(graph.pos)
    number={v:i for i,v in enumerate(labels)}
    arcs=[(number[v],number[w]) for v,w in edges]
    req=[graph.degree_out[v] for v in labels]
    all_ids=range(len(labels))
    def visit(remaining,goal):
        while True:
            incident=[[] for _ in labels]
            for j in remaining:
                u,v=arcs[j]
                incident[u].append(j)
                incident[v].append(j)
            if any(goal[v]<0 or goal[v]>len(incident[v]) for v in all_ids):
                return 0
            if not remaining:
                return 1
            choices={}
            for u in all_ids:
                if not incident[u] or goal[u] not in (0,len(incident[u])):
                    continue
                for j in incident[u]:
                    v,w=arcs[j]
                    source=u if goal[u] else (w if u==v else v)
                    if j in choices and choices[j]!=source:
                        return 0
                    choices[j]=source
            if not choices:
                break
            for u in choices.values(): goal[u]-=1
            remaining=remaining.difference(choices)
        j=min(remaining,key=lambda k:sum(len(incident[v]) for v in arcs[k]))
        total=0
        for u in arcs[j]:
            next_goal=goal.copy()
            next_goal[u]-=1
            total+=visit(remaining-{j},next_goal)
        return total
    return visit(set(range(len(arcs))),req)


def write_tikz(graph,filename,primal=False):
    if primal:
        pos,colored,boundary,bends,polygons=make_web(graph,True)
        edges=colored
    else:
        _,edges,_=incidence(graph)
        pos=graph.pos
    def point(p):
        # Coordinates that round to zero use the same spelling on every Python version.
        return f"({p[0]:.3f},{p[1]:.3f})".replace("-0.000", "0.000")
    def xy(v):
        return point(pos[v])
    lines=[r"\begin{tikzpicture}[line join=round,line cap=round]"]
    if not primal:
        for cycle in graph.cells:
            shade="flowerpale" if any(x.startswith("ear") for x in cycle) else "flowerice"
            lines.append(r"\fill["+shade+"] "+" -- ".join(xy(v) for v in cycle)+" -- cycle;")
    if primal:
        for red,poly in polygons.items():
            conn=defaultdict(list)
            for u,v in poly:
                conn[u].append(v)
                conn[v].append(u)
            first=min(conn)
            path=[]
            u,nxt=first,conn[first][0]
            while True:
                path.append(xy(u))
                e=edge(u,nxt)
                extras=bends.get(e,())
                if e[0]!=u:
                    extras=extras[::-1]
                path.extend(map(point,extras))
                old,u=u,nxt
                if u==first: break
                nxt,=[w for w in conn[u] if w!=old]
            shade="flowerpale" if graph.degree_out[red]==2 else "flowerice"
            lines.append(r"\fill["+shade+"] "+" -- ".join(path)+" -- cycle;")
    for u,v in edges:
        style="flowerblue,line width=.85pt" if primal else "flowerred,line width=.75pt"
        route=[xy(u)]
        if primal:
            route.extend(map(point,bends.get((u,v),())))
        route.append(xy(v))
        lines.append(r"\draw["+style+"] "+" -- ".join(route)+";")
    for v in pos:
        if primal:
            if v not in boundary:
                lines.append(r"\fill[flowerblue] "+xy(v)+" circle (.025);")
        else:
            mark=graph.degree_out[v]==2
            lines.append(r"\draw[draw=flowerred,fill="+("flowerred" if mark else "white")+"] "+
                         xy(v)+" circle ("+(".072" if mark else ".053")+");")
    lines.append(r"\end{tikzpicture}")
    Path(filename).write_text("\n".join(lines)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through",type=int,default=40)
    parser.add_argument("--example",type=int,default=13)
    parser.add_argument("--draw-red")
    parser.add_argument("--draw-web")
    args=parser.parse_args()
    for value in range(4,args.through+1):
        g=construct(value)
        make_web(g)
        assert orientation_count(g)==value, value
    g=construct(args.example)
    print(f"Verified full edge-orientation counts and primal pigment data at n=4,...,{args.through}.")
    print(f"n={args.example}, word={g.operations or 'empty'}, boundary={len(make_web(g)[2])}.")
    if args.draw_red: write_tikz(g,args.draw_red)
    if args.draw_web: write_tikz(g,args.draw_web,True)
