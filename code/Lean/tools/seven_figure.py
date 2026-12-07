"""Check the two graph transcriptions in DrawnSeven.lean against Figure 30."""

from ast import literal_eval
from hashlib import sha256
from math import dist
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[3]
FIGURE = ROOT / "figures/branched-flower-optimization.pdf"
LEAN = ROOT / "code/Lean/Applications/Applications/DrawnSeven.lean"
EXPECTED = "49864f519a6e0a44f36311c1f852e8630fa209c95e2a0716d20d7ef9d838773e"
NUMBER = re.compile(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?")


def paths(svg):
    edges, markers = [], []
    for path in ET.parse(svg).findall(".//{*}path"):
        stroke = [float(t) for t in NUMBER.findall(path.get("stroke", ""))]
        if len(stroke) != 3 or not (stroke[0] > 2 * stroke[1] > stroke[2]):
            continue
        coordinates = iter(map(float, NUMBER.findall(path.attrib["d"])))
        points = list(zip(coordinates, coordinates, strict=True))
        if path.get("fill") == "none":
            assert len(points) == 2
            edges.append(tuple(points))
        else:
            assert path.get("d").count("C") == 4
            center = tuple((min(d) + max(d)) / 2 for d in zip(*points))
            markers.append((center, path.get("fill") == path.get("stroke")))
    assert len(edges) == 72 and len(markers) == 60
    return edges, markers


def compare(drawing, declaration, markers, module):
    vertices = sorted({v for edge in drawing for v in edge})
    assert len(vertices) == 30 and len(set(map(frozenset, drawing))) == 36
    assert len({v[0] for v in vertices}) > 1
    marked = []
    for i, vertex in enumerate(vertices):
        hits = [filled for center, filled in markers if dist(center, vertex) < .02]
        assert len(hits) == 1
        if hits[0]:
            marked.append(i)
    edges = [(vertices.index(u), vertices.index(v)) for u, v in drawing]
    for name, actual in [(declaration, edges), (declaration + "Marked", marked)]:
        line = re.search(rf"^def {name} : .* := (\[.*\])$", module, re.MULTILINE)
        assert line is not None and literal_eval(line[1]) == actual, name
    print(f"{declaration}: all {len(edges)} edges and {len(marked)} marked vertices agree")


def main():
    assert sha256(FIGURE.read_bytes()).hexdigest() == EXPECTED
    with TemporaryDirectory() as scratch:
        svg = Path(scratch) / "figure.svg"
        subprocess.run(["pdftocairo", "-svg", str(FIGURE), str(svg)], check=True)
        edges, markers = paths(svg)
    module = LEAN.read_text()
    # The blank space between the panels separates two connected components.
    for left, name in [(True, "chain"), (False, "branch")]:
        drawing = [edge for edge in edges if (edge[0][0] < 160) == left]
        assert all((v[0] < 160) == left for edge in drawing for v in edge)
        compare(drawing, name, markers, module)


if __name__ == "__main__":
    main()
