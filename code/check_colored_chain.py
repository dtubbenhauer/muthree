"""Verify a pigment coloring for Robert's projection on a chain of flowers.

Construct all vertices of the actual planar web, with the two new vertices
of each octagon. Check each red-edge unzip, the two gray legs in each digon,
and the compatible coloring of the reduction. Also optionally write a TikZ
picture for a chosen chain. No foam homology or KL software is used.
"""
import argparse
import itertools
import math
from collections import defaultdict
from pathlib import Path

# Ordered counterclockwise in the plane.
DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def add(c, d):
    return c[0] + d[0], c[1] + d[1]


def center_coords(c):
    return math.sqrt(3) * (c[0] + c[1]) / 2, (c[1] - c[0]) / 2


def key(u, v):
    return tuple(sorted((u, v)))


def corners(f):
    neighbors = [add(f, d) for d in DIRECTIONS]
    return [("v", tuple(sorted((f, neighbors[i-1], neighbors[i])))) for i in range(6)]


def avg(x, y, amount):
    return tuple((1-amount)*a + amount*b for a, b in zip(x, y))


def build(marks):
    n = 1 + len(marks)
    centers = {(i, i) for i in range(n)}
    red = {add(z, d) for z in centers for d in DIRECTIONS}
    assert red.isdisjoint(centers)
    hexagons = red | centers
    # Keep both sides of every web edge, including the exterior.
    side_faces = defaultdict(set)
    position = {}
    for h in hexagons:
        c = corners(h)
        for corner in c:
            points = [center_coords(z) for z in corner[1]]
            position[corner] = tuple(sum(x) / 3 for x in zip(*points))
        for u, v in zip(c, c[1:] + c[:1]):
            side_faces[key(u, v)].add(h)
    # Each doubled join has exactly one exposed edge at each candidate face.
    chosen = set()
    for i, m in enumerate(marks):
        upper, lower = (i, i+1), (i+1, i)
        assert {upper, lower} in side_faces.values()
        for h in upper, lower:
            assert sum(fs == {h} for fs in side_faces.values()) == 1
        h = upper if m == "T" else lower
        chosen.add(h)
        (edge,) = [e for e, fs in side_faces.items() if fs == {h}]
        del side_faces[edge]
        u, v = edge
        a, b = ("s", h, 0), ("s", h, 1)
        position[a] = avg(position[u], position[v], 1/3)
        position[b] = avg(position[u], position[v], 2/3)
        for e in key(u, a), key(a, b), key(b, v):
            side_faces[e] = {h}
    incident = defaultdict(set)
    for edge in side_faces:
        for v in edge:
            incident[v].add(edge)
    degree_two = {v for v, es in incident.items() if len(es) == 2}
    assert len(degree_two) == 6*n+6
    gray = {}
    for v in degree_two:
        (h,) = set.union(*(side_faces[e] for e in incident[v]))
        assert h in red
        gray[v] = h
        end = ("b", v)
        if v[0] == 's':
            # The two extra boundary legs point away from the exposed side.
            neighbor, = {d for d in (add(h, j) for j in DIRECTIONS) if d not in hexagons}
            delta = tuple(b-a for a, b in zip(center_coords(h), center_coords(neighbor)))
        else:
            delta = tuple(b-a for a, b in zip(center_coords(h), position[v]))
        length = math.hypot(*delta)
        position[end] = tuple(x + .34*d/length for x, d in zip(position[v], delta))
    red_edge = {e: fs for e, fs in side_faces.items() if len(fs & red) == 2}
    red_neighbors = {h: set() for h in red}
    for fs in red_edge.values():
        f, g = fs
        red_neighbors[f].add(g)
        red_neighbors[g].add(f)
    # Put the upper branch in class 0. Other choices exchange 0 and 1.
    root = (0, 1)
    pigment = {root: 0}
    todo = [root]
    while todo:
        f = todo.pop()
        for g in red_neighbors[f]:
            if g not in pigment:
                pigment[g] = 1-pigment[f]
                todo.append(g)
            assert pigment[g] != pigment[f]
    assert len(pigment) == 4*n+2
    assert len(red_edge) == 5*n+1
    short = set()
    no_gray = set()
    for f in red:
        gray_vertices = [v for v, g in gray.items() if g == f]
        if not gray_vertices:
            no_gray.add(f)
            assert len(red_neighbors[f]) == 3
            continue
        assert len(gray_vertices) == 2
        edge = key(*gray_vertices)
        assert side_faces[edge] == {f}
        short.add(edge)
        assert len(red_neighbors[f]) == (3 if f in chosen else 2)
    assert len(no_gray) == n-1
    assert len(short) == 3*n+3
    edge_color = {}
    for e, fs in side_faces.items():
        if e in red_edge:
            color = 2
        else:
            (f,) = fs & red
            color = 1-pigment[f] if e in short else pigment[f]
        edge_color[e] = color
    for v in gray:
        e = key(v, ("b", v))
        incident[v].add(e)
        edge_color[e] = 2
    for es in incident.values():
        assert sorted(edge_color[e] for e in es) == [0, 1, 2]
    # Robert's smoothing separately joins the two remaining half-edges
    # running along f and the two running along g. Both equalities are
    # checked on the original graph, with every subdivision present.
    for e, fs in red_edge.items():
        for f in fs:
            continuation = []
            for v in e:
                next_edge, = [h for h in incident[v] if h != e and f in side_faces.get(h, set())]
                continuation.append(edge_color[next_edge])
            assert continuation == [pigment[f]] * 2
    return dict(n=n, marks=marks, pos=position, edges=edge_color, chosen=chosen,
                red=red, no_gray=no_gray, pigment=pigment, short=short, red_edge=red_edge,
                gray=gray)


def tikz(chain, target):
    names = ["hexblue", "hexred", "hexgray"]
    lines = [r"\begin{tikzpicture}[line cap=round,line join=round,x=10mm,y=10mm]",
             r"\definecolor{hexblue}{HTML}{15619B}",
             r"\definecolor{hexred}{HTML}{C54C36}",
             r"\definecolor{hexgray}{HTML}{282C2E}"]
    def xy(p):
        return f"({p[0]:.4f},{p[1]:.4f})"
    for (u, v), col in sorted(chain["edges"].items()):
        lines.append(r"\draw["+names[col]+",line width=.92pt] "+xy(chain["pos"][u])+" -- "+xy(chain["pos"][v])+";")
    for v, p in sorted(chain["pos"].items()):
        if v[0] != "b":
            lines.append(r"\fill[hexgray] "+xy(p)+" circle[radius=.68pt];")
    for f in sorted(chain["red"]):
        col = chain["pigment"][f]
        label = r"\alpha" if col == 0 else r"\beta"
        lines.append(r"\node[text="+names[col]+r",font=\scriptsize] at "+xy(center_coords(f))+" {$"+label+"$};")
    lines.append(r"\end{tikzpicture}")
    target.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check-to", type=int, default=6)
    cli.add_argument("--marks", default="TT", help="T or B for each join")
    cli.add_argument("--tikz", type=Path, help="optional TikZ output for --marks")
    opt = cli.parse_args()
    if any(m not in "TB" for m in opt.marks) or opt.check_to < 1:
        cli.error("Marks must be T/B and --check-to must be positive.")
    for n in range(1, opt.check_to+1):
        for choices in itertools.product("TB", repeat=n-1):
            chain = build("".join(choices))
        print(f"{n} flowers: {2**(n-1)} choices; {len(chain['red_edge'])} red-edge unzips, "
              f"{len(chain['short'])} digons, {len(chain['no_gray'])} circles.")
    if opt.tikz:
        tikz(build(opt.marks), opt.tikz)
