"""Count extensions of the periodic honeycomb coloring on one flower disk.

The boundary legs use the coloring of the infinite hexagonal lattice in
Section 5A. Check the closed formula for the number of boundary legs too.
"""
from collections import Counter

DIR = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def add(f, d):
    return (f[0] + d[0], f[1] + d[1])


def face_color(f):
    return (f[0] + 2 * f[1]) % 3


def disk(radius):
    cells = {(i, j) for i in range(-radius, radius + 1)
             for j in range(-radius, radius + 1) if abs(i + j) <= radius}
    vertices, edges = set(), set()
    for f in cells:
        adjacent = [add(f, d) for d in DIR]
        cycle = [tuple(sorted((f, adjacent[j - 1], adjacent[j]))) for j in range(6)]
        vertices.update(cycle)
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            edges.add(tuple(sorted((a, b))))
    index = {v: k for k, v in enumerate(sorted(vertices))}
    masks = [0] * len(vertices)
    valences = Counter()
    for a, b in edges:
        pair = set(a).intersection(b)
        assert len(pair) == 2
        color = 3 - sum(face_color(f) for f in pair)
        for v in (a, b):
            assert not masks[index[v]] & 1 << color
            masks[index[v]] |= 1 << color
            valences[index[v]] += 1
    # At a bivalent perimeter vertex the missing color fixes its external leg.
    used = [7 ^ mask if valences[v] == 2 else 0 for v, mask in enumerate(masks)]
    return sorted((index[a], index[b]) for a, b in edges), used


def count_extensions(edges, used):
    """Branch on an uncolored edge with the fewest legal colors."""
    if not edges:
        assert all(m == 7 for m in used)
        return 1
    i = min(range(len(edges)),
            key=lambda i: (7 ^ (used[edges[i][0]] | used[edges[i][1]])).bit_count())
    a, b = edges[i]
    available = 7 ^ (used[a] | used[b])
    remaining = edges[:i] + edges[i+1:]
    total = 0
    while available:
        bit = available & -available
        available ^= bit
        used[a] ^= bit
        used[b] ^= bit
        total += count_extensions(remaining, used)
        used[a] ^= bit
        used[b] ^= bit
    return total


if __name__ == "__main__":
    for radius in range(1, 12):
        _, boundary = disk(radius)
        assert sum(bool(m) for m in boundary) == 6 * (radius + 1)
    edges, boundary = disk(1)
    assert (len(edges), len(boundary), sum(bool(m) for m in boundary)) == (30, 24, 12)
    d = count_extensions(edges, boundary)
    assert d == 21
    print("Boundary has 6(L+1) legs for 1 <= L <= 11.")
    print("The periodic boundary coloring of one flower has 21 extensions.")
