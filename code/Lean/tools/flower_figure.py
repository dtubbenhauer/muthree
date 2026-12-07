"""Recount the colorings on the two flowers and the six arcs in main.tex, §5A."""

from collections import Counter, defaultdict
from math import atan2
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory
from xml.etree import ElementTree

FIGURE = Path(__file__).resolve().parents[3] / "figures/flower_colorings.pdf"
NUMBER = re.compile(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?")


def read_edges(svg):
    edges = []
    transforms = set()
    for path in ElementTree.parse(svg).findall(".//{*}path"):
        if path.get("fill") != "none" or not path.get("stroke"):
            continue
        coords = iter(map(float, NUMBER.findall(path.attrib["d"])))
        points = list(zip(coords, coords, strict=True))
        edges.append((points[0], points[-1], path.attrib["stroke"]))
        transforms.add(path.get("transform"))
    assert len(transforms) == 1
    return edges


def incidence(edges):
    vertices = defaultdict(list)
    for i, (u, v, _) in enumerate(edges):
        vertices[u].append(i)
        vertices[v].append(i)
    return vertices


def components(edges):
    vertices = incidence(edges)
    remaining = set(vertices)
    while remaining:
        start = remaining.pop()
        frontier, indices = [start], set()
        while frontier:
            for i in vertices[frontier.pop()]:
                indices.add(i)
                for w in edges[i][:2]:
                    if w in remaining:
                        remaining.remove(w)
                        frontier.append(w)
        yield [edges[i] for i in sorted(indices)]


def clockwise_legs(edges):
    vertices = incidence(edges)
    legs = [v for v, ids in vertices.items() if len(ids) == 1]
    x0 = sum(x for x, _ in legs) / len(legs)
    y0 = sum(y for _, y in legs) / len(legs)
    # The common SVG transformation reflects the source y-axis.
    legs.sort(key=lambda pt: atan2(pt[1] - y0, pt[0] - x0))
    return [vertices[v][0] for v in legs]


def count_extensions(edges, pigments):
    vertices = incidence(edges)
    assert Counter(map(len, vertices.values())) == {1: 12, 3: 24}
    fixed = {i: edges[i][2] for i in clockwise_legs(edges)}
    neighbors = []
    for i, (u, v, _) in enumerate(edges):
        adjacent = (set(vertices[u]) | set(vertices[v])) - {i}
        assert all(edges[i][2] != edges[j][2] for j in adjacent)
        neighbors.append(adjacent)

    def count():
        if len(fixed) == len(edges):
            return 1
        choices = ((i, pigments - {fixed[j] for j in group if j in fixed})
                   for i, group in enumerate(neighbors) if i not in fixed)
        i, colors = min(choices, key=lambda item: len(item[1]))
        total = 0
        for color in colors:
            fixed[i] = color
            total += count()
            del fixed[i]
        return total

    return count()


def main():
    with TemporaryDirectory() as folder:
        svg = Path(folder) / "flower.svg"
        run(["pdftocairo", "-svg", str(FIGURE), str(svg)], check=True)
        edges = read_edges(svg)
    parts = list(components(edges))
    assert sorted(map(len, parts)) == [1] * 6 + [42] * 2
    arcs = [edge for part in parts if len(part) == 1 for edge in part]
    period = [arcs[i][2] for i in clockwise_legs(arcs)]
    pigments = {color for _, _, color in edges}
    assert len(pigments) == 3
    for flower in (part for part in parts if len(part) == 42):
        assert [flower[i][2] for i in clockwise_legs(flower)] == period
        assert count_extensions(flower, pigments) == 21
    assert len(set(clockwise_legs(arcs))) == 6
    print("Both printed flowers have 21 extensions. Their cyclic boundary pigments "
          "agree with the uniquely colored six-arc matching.")


if __name__ == "__main__":
    main()
