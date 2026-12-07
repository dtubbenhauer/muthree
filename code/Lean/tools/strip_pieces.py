"""Compare the Lean flower-chain fragments with the manuscript sources.

Run with python3 -B code/Lean/tools/strip_pieces.py. This reads the source files and
checks finite local identifications. Induction for arbitrary strings of marks
and the Laurent coefficient computations are in the Lean modules.
"""
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
PAPER = LEAN.parents[1]
sys.path.insert(0, str(PAPER / "code"))
import color_transfer as source


def check(ok, why):
    if not ok:
        raise ValueError(why)


def physical_matching(marks):
    graph = source.build(marks)
    adj, border = source.border_data(graph)
    color = {border[0]: False}
    pending = [border[0]]
    while pending:
        a = pending.pop()
        for b in adj[a]:
            if b not in color:
                color[b] = not color[a]
                pending.append(b)
            check(color[b] != color[a], "conflicting boundary signs")
    items = [(graph["gray"][v[1]], v) for v in border]
    cups = []
    while items:
        j = next(i for i in range(len(items) - 1) if items[i][0] == items[i+1][0])
        a, b = items[j][1], items[j+1][1]
        check(color[a] != color[b], "equal signs on cup")
        cups.append((a, b, color[a]))
        del items[j:j+2]
    return cups


def incidence(vertices, edges, adj, xy, factors, cups, west, east, unbend=()):
    ids = {edge: i for i, edge in enumerate(edges)}
    seen, pending, atom = set(), set(vertices), []
    while pending:
        def priority(v):
            incident = (ids[source.edge(u, v)] for u in adj[v])
            return -sum(i in seen for i in incident), *xy[v]
        v = min(pending, key=priority)
        incident = {source.edge(v, u) for u in adj[v]}
        shape, sign, left, right = factors[v]
        third, = incident - {left, right}
        atom.append((ids[left], ids[right], ids[third], shape == "y", bool(sign)))
        seen.update(ids[e] for e in incident)
        pending.remove(v)
    boundary = {v: ids[e] for e in edges if e not in west and e not in east
                for v in e if v[0] == 'b'}
    return (
        (len(ids), atom, [(ids[e], bool(s)) for e, signs in cups.items() for s in signs],
         [ids[e] for e in west], [ids[e] for e in east], list(map(bool, unbend))),
        boundary, (edges, xy, west, east)
    )


def compare_figure(drawing):
    edges, xy, west, east = drawing
    def point(coords):
        x,y=coords
        return (round((x-7)/6,3), round(y/12,3))
    def canonical(a,b):
        return tuple(sorted((a,b)))
    expected = {canonical(point(xy[a]),point(xy[b])) for a,b in edges}
    fig = (PAPER / "figures" / "single-cell.tex").read_text()
    paths = re.findall(r"\\draw\[flowerblue,[^\]]*\] \(([-.\d]+),([-.\d]+)\)--\(([-.\d]+),([-.\d]+)\);", fig)
    actual = {canonical((float(x),float(y)),(float(z),float(w))) for x,y,z,w in paths}
    check(expected == actual, "single-cell.tex differs at one or more edges")
    points = set(re.findall(r"at \(([-.\d]+),([-.\d]+)\) \{\$(.*?)\$\};", fig))
    for side, cut, sign in [("left",west,"+"),("right",east,"-")]:
        for label, e in zip("abc",cut):
            boundary, = [v for v in e if v[0]=='b']
            x,y = point(xy[boundary])
            name = label + ("'" if side == "right" else "") + "^{" + sign + "}"
            check((f"{x:.3f}",f"{y:.3f}",name) in points, f"misidentified {name} in single-cell.tex")
    print(f"Single-cell figure agrees at every one of {len(expected)} edges and all six ordered seam labels.")


def atom_literal(x):
    if isinstance(x,bool):
        return str(x).lower()
    if isinstance(x,int):
        return str(x)
    if isinstance(x,tuple):
        return "(" + ",".join(map(atom_literal,x)) + ")"
    return "[" + ",".join(map(atom_literal,x)) + "]"


def piece_literal(piece):
    n, vertices, cups, west, east, unbend = piece
    atoms = "[" + ",".join("⟨" + ",".join(map(atom_literal,v)) + "⟩" for v in vertices) + "]"
    return "⟨"+",".join([str(n),atoms,*map(atom_literal,[cups,west,east,unbend])])+"⟩"


def lean_value(text, name):
    capture = re.search(rf"^def {name} : [^\n]*? :=\s*(.*?)(?=\n(?:def |theorem |end ))",
                        text, re.S | re.M)
    check(capture, f"missing Lean data value {name}")
    return re.sub(r"\s+", "", capture.group(1))


def circuit_description(m, **kwargs):
    def capture(V,edges,adj,xy,factors,unary,W,E,unbend=()):
        ids={e:i for i,e in enumerate(edges)}
        g={'pos':xy,'edges':set(edges)}
        graph=source.build(m)
        ga,gb=source.border_data(graph)
        sign={gb[0]:0};q=[gb[0]]
        while q:
            x=q.pop()
            for v in ga[x]:
                if v not in sign:sign[v]=1-sign[x];q.append(v)
        base=next((v for v in W[0] if v[0]=='b'),None) if W else gb[0]
        sg=unbend[0] if W else sign[base]
        adj,bd=source.border_data(g);k=bd.index(base);bd=bd[k:]+bd[:k]
        sign={base:sg};q=[base]
        while q:
            x=q.pop()
            for v in adj[x]:
                if v not in sign:sign[v]=1-sign[x];q.append(v)
        front=[(v,adj[v][0]) for v in bd]; interior=set(V); program=[]
        while front:
            options=[]
            for j,((a,b),(c,d)) in enumerate(zip(front,front[1:])):
                if a==d and b==c:options.append((-10**6,0,0,j,'cup'))
                if b==d and b in interior:options.append((xy[b][0],xy[b][1],1,j,'y'))
            for j,(a,b) in enumerate(front):
                if b in interior:options.append((xy[b][0],xy[b][1],2,j,'lam'))
            _,_,_,j,op=min(options);a,b=front[j];program.append((op,j,op=='cup' and not sign[a]))
            if op=='cup':del front[j:j+2]
            elif op=='y':
                c=front[j+1][0];e,=set(adj[b])-{a,c}
                front[j:j+2]=[(b,e)];interior.remove(b)
            else:
                k=adj[b].index(a);c,d=adj[b][(k+1)%3],adj[b][(k+2)%3]
                front[j:j+1]=[(b,c),(b,d)];interior.remove(b)
        wireids=[ids[source.edge(x,adj[x][0])] for x in bd]
        win=[ids[e] for e in W];ein=[ids[e] for e in E]

        returnsig=[not sign[x] for x in bd[len(win):]]
        actual_in=[bool(s) for s in reversed(unbend)] # complementary to dual positives
        west_order=win[::-1]; outids=wireids[len(win):]
        # execute invariant next to three inert inputs, then pair them to duals
        ops=[(op,j+len(win),sgn) for op,j,sgn in reversed(program)]
        ops+= [('sigma',j,False) for j in reversed(range(len(win)))]
        free=sorted(set(outids)-set(ein))

        return actual_in, returnsig, ops, west_order, outids, free, ein
    source.contract=capture
    return source.local_piece(m,**kwargs)

def compare_circuit(name, marks, cuts, cups, lean):
    ins, outs, ops, west, outputs, free, east = circuit_description(marks, **cuts)
    top = outputs.index(east[-1]) if east else len(outputs)
    remaining = [(wire, sign) for wire, sign in zip(outputs, outs) if wire in free]
    matching = []
    while remaining:
        i = next(i for i in range(len(remaining)-1)
                 if any((remaining[i][0], remaining[i+1][0]) == (a,b) for a,b,_ in cups))
        matching.append(("cup", i, remaining[i][1]))
        del remaining[i:i+2]

    def program(items):
        commands = []
        for op, i, sign in items:
            name = ("positiveCup" if sign else "negativeCup") if op == "cup" else op
            commands.append(f"({i},.{name})")
        return "[" + ",".join(commands) + "]"

    expected = [atom_literal(ins), atom_literal(outs), program(ops), program(reversed(matching)),
                *map(atom_literal, (west, outputs, free, east, top))]
    check(lean_value(lean, name+"Data") == "⟨"+",".join(expected)+"⟩", "typed program mismatch: "+name)


def check_new_prefix():
    """Read the new typed program from Lean, then construct its ordered graph."""
    text = (LEAN / "MuThree" / "Strip.lean").read_text()
    program = re.search(r"def prefixProgram : List Step :=(.*?)theorem prefix_types", text, re.S)
    check(program, "missing Lean prefix program")
    ops = re.findall(r"\(([hy]),(\d+)\)", program.group(1))
    check(len(ops) == 16, "incorrect prefix program length")
    frontier = ["i0", "i1", "i2"]
    edges = set()
    def add(a,b):
        edges.add(tuple(sorted((a,b))))
    for number,(operator,position) in enumerate(reversed(ops)):
        i=int(position)
        name=f"s{number}"
        if operator == "y":
            add(frontier[i],name)
            frontier[i:i+1] = [name,name]
        else:
            l,r=name+"l",name+"r"
            add(frontier[i],l)
            add(frontier[i+1],r)
            add(l,r)
            frontier[i:i+2] = [l,r]
    for j,node in enumerate(frontier):
        add(node,f"o{j}")
    fig = (PAPER / "figures" / "finite-prefix-web.tex").read_text()
    lines = re.search(r"\\draw\[web\](.*?);",fig,re.S)
    check(lines,"missing web drawing in finite-prefix-web.tex")
    drawn = {tuple(sorted(e)) for e in re.findall(r"\((\w+)\) -- \((\w+)\)", lines.group(1))}
    check(len(frontier)==12 and edges==drawn,"prefix circuit disagrees with drawn edges")
    print(f"Typed sixteen-step prefix reproduces all {len(edges)} drawn edges, including the three inputs and twelve ordered outputs.")


def main():
    check_new_prefix()
    local = (LEAN / "MuThree" / "StripMassPieces.lean").read_text()
    matching = (LEAN / "MuThree" / "StripMassMatching.lean").read_text()
    samples = [
        ("",None,None,"single","singleCups"),
        ("T",None,0,"leftCap","leftCups"), ("B",None,0,"leftCap",None),
        ("TT",0,1,"middleCell","middleCups"), ("TB",0,1,"middleCell",None),
        ("BT",0,1,"middleBT",None), ("BB",0,1,"middleBT",None),
        ("T",0,None,"rightCap","rightCups"), ("B",0,None,"rightBottom",None),
    ]
    original = source.contract
    try:
        source.contract = incidence
        for marks, left, right, name, cupname in samples:
            source.contract = incidence
            piece, boundary, drawing = source.local_piece(marks, left, right)
            check(piece_literal(piece) == lean_value(local,name), f"incidence mismatch: {name}")
            if cupname:
                pairs = [(boundary[a],boundary[b],s) for a,b,s in physical_matching(marks)
                         if a in boundary and b in boundary]
                check(len(pairs)*2 == len(boundary), f"matching straddles {name}")
                check(atom_literal(pairs) == lean_value(matching,cupname), f"cup mismatch: {cupname}")
                circuit_names = {"single":"one", "leftCap":"left", "middleCell":"cell", "rightCap":"right"}
                typed = (LEAN / "MuThree" / "StripAllTopData.lean").read_text()
                compare_circuit(circuit_names[name], marks, {"left":left,"right":right}, pairs,typed)
            if name == "middleCell" and marks == "TT":
                compare_figure(drawing)
    finally:
        source.contract = original
    print("All nine mark/cut extractions, all four matching lists and all eight typed web/cup programs reproduce the Lean sources.")


if __name__ == "__main__":
    main()
