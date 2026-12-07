"""Check the charge distribution of the chosen tableaux in Section 7C.

Run python3 check_charge.py for m=2,...,6, or add --max-m 7 to include
all 32,768 roundings at m=7. Only the Python standard library is needed.
The product being checked counts this subfamily of tableaux.
"""

import argparse
from collections import Counter
from itertools import product


def gt_shapes(m, down_first):
    """Yield the successive Young diagrams of entries at most i."""
    n = 2 * m + 1
    choices = iter(down_first)
    for i in range(1, n + 1):
        # Keep twice the row entries so that the half-integers stay exact.
        twice = [n + i - 2 * j - 2 for j in range(1, i + 1)]
        if i >= 2:
            twice[0] -= 2
            twice[-1] += 2
        if i == 2:
            twice = [2 * (m - 1)] * 2
        elif i % 2 == 0:
            for pair in range(i // 2):
                sign = 1
                if 0 < pair < i // 2 - 1 and next(choices):
                    sign = -1
                twice[2 * pair] += sign
                twice[2 * pair + 1] -= sign
        assert all(value % 2 == 0 for value in twice)
        yield [value // 2 for value in twice]


def reading_word(m, down_first):
    n = 2 * m + 1
    rows = [[] for _ in range(n)]
    previous = []
    for letter, shape in enumerate(gt_shapes(m, down_first), start=1):
        assert all(shape[j] >= entry >= shape[j + 1] for j, entry in enumerate(previous))
        assert sum(shape) - sum(previous) == m - 1
        for j, (current, old) in enumerate(zip(shape, previous + [0])):
            rows[j].extend([letter] * (current - old))
        previous = shape
    return [letter for row in reversed(rows) for letter in row]


def charge(word, n):
    """Extract charge subwords by scanning right-to-left, cyclically."""
    positions = [[] for _ in range(n + 1)]
    for j, letter in enumerate(word):
        positions[letter].append(j)
    total = 0
    while positions[1]:
        last = positions[1].pop()
        for letter in range(2, n + 1):
            available = positions[letter]
            for index in range(len(available) - 1, -1, -1):
                if available[index] < last:
                    last = available.pop(index)
                    break
            else:
                # Wrapping before letter j adds one to the charge index
                # of each of the remaining letters j,...,n.
                total += n - letter + 1
                last = available.pop()
    return total


def product_coefficients(m):
    n = 2 * m + 1
    polynomial = Counter({m * (m - 1): 1})
    for s in range(3, m + 1):
        degree = n - 2 * s
        multiplicity = 2 ** (s - 2) - 1
        extra = {d + degree: a * multiplicity for d, a in polynomial.items()}
        polynomial.update(extra)
    return polynomial


def check(m):
    free_pairs = (m - 1) * (m - 2) // 2
    measured = Counter()
    for rounding in product((False, True), repeat=free_pairs):
        word = reading_word(m, rounding)
        measured[charge(word, 2 * m + 1)] += 1
    expected = product_coefficients(m)
    if measured != expected:
        raise ValueError(f"m={m}: measured {dict(measured)}, expected {dict(expected)}")
    print(f"{m:2d} {sum(measured.values()):10d} {min(measured):11d} "
          f"{max(measured):11d} {measured[max(measured)]:14d}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=6, choices=range(2, 8))
    options = parser.parse_args()
    print(" m   tableaux  min charge  max charge  count at max")
    for m in range(2, options.max_m + 1):
        check(m)
