"""Trace the faces of the annular transfer word in Appendix B.

Run python3 check_annular_faces.py (4 <= m <= 30 by default).
Each half-edge has a direction in a cut-open cylinder, read E,N,W,S.
The two boundary circles are contracted to marked vertices before tracing.
Only genuine trivalent vertices count towards the length of an interior face.
"""

import argparse
from collections import Counter


def transfers(m):
    period = 2 * m - 1
    for sweep in range(m - 1):
        for i in range(period):
            yield i, (i + 1) % period, m - sweep + int(i < m - 1 - sweep), 1
    for i in range(period - 1 - m % 2):
        yield i, i + 1, 1, 1
    for sweep in range(m - 1):
        for i in reversed(range(period)):
            yield (i + 1) % period, i, m - 1 - sweep + int(i >= m + sweep), -1


def interior_faces(m):
    period = 2 * m - 1
    rotations = [[], []]
    opposite = []
    vertex = []
    last = [None] * period
    mass = [0] * period
    last[0], mass[0] = 0, 2 * m + 1

    def new_vertex():
        rotations.append([])
        return len(rotations) - 1

    def edge(left, slot_left, right, slot_right):
        h = len(opposite)
        rotations[left].append((slot_left, h))
        rotations[right].append((slot_right, h + 1))
        opposite.extend((h + 1, h))
        vertex.extend((left, right))

    for i, j, thickness, direction in transfers(m):
        assert i != j and 0 < thickness <= mass[i]
        source, target = new_vertex(), new_vertex()
        edge(last[i], 1, source, 3)
        if mass[j]:
            edge(last[j], 1, target, 3)
        edge(source, 0 if direction == 1 else 2, target, 2 if direction == 1 else 0)
        mass[i] -= thickness
        mass[j] += thickness
        last[i] = source if mass[i] else None
        last[j] = target

    assert sum(mass) == 2 * m + 1 and all(mass)
    for i, end in enumerate(last):
        edge(end, 1, 1, i)

    successor = [None] * len(opposite)
    for around in rotations:
        order = [h for _, h in sorted(around)]
        for a, b in zip(order, order[1:] + order[:1]):
            successor[opposite[a]] = b

    seen = set()
    lengths = []
    total_faces = 0
    for start in range(len(opposite)):
        if start in seen:
            continue
        vertices = []
        h = start
        while h not in seen:
            seen.add(h)
            vertices.append(vertex[h])
            h = successor[h]
        assert h == start
        total_faces += 1
        if 0 not in vertices and 1 not in vertices:
            lengths.append(sum(len(rotations[u]) == 3 for u in vertices))
    assert len(rotations) - len(opposite) // 2 + total_faces == 2
    return Counter(lengths)


def predicted(m):
    return Counter({5: 3, 6: 2 * m * m - m - 7 - 2 * (m % 2), 7: 2 + m % 2})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=30)
    args = parser.parse_args()
    for m in range(4, args.max_m + 1):
        measured = interior_faces(m)
        assert measured == predicted(m), (m, measured, predicted(m))
        if m in (4, 5, 6, args.max_m):
            print(f"m={m:2d}: {dict(sorted(measured.items()))}")
