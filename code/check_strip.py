"""Check the local tensor calculations of Hexagons in hexagons, §5 and Appendix A.

Run with python3 check_strip.py. Uses only the Python standard library.
The tensors below are the Y, H, cup, merge and tripod tables in G+26b, §3C.
For the middle block we use the original corrected map T and directly apply
its gauge, independently of the alternate capping formula used in G+26b.
"""

from collections import Counter
from itertools import permutations, product


LETTERS = "ABC"
STATES = ["".join(word) for word in product(LETTERS, repeat=3)]
PERMUTATIONS = ["".join(word) for word in permutations(LETTERS)]
SPLITS = {a: [(pair, 0), (pair[::-1], 1)]
          for a, pair in zip(LETTERS, ["AB", "AC", "BC"])}
MERGES = {pair: a for a, terms in SPLITS.items() for pair, _ in terms}
CUP = [("AC", 0), ("BB", 1), ("CA", 2)]
H = {
    "AA": [("AA", 0)], "AB": [("BA", 0)], "AC": [("AC", -1), ("BB", 0)],
    "BA": [("AB", 0)], "BB": [("AC", 0), ("CA", 0)], "BC": [("CB", 0)],
    "CA": [("BB", 0), ("CA", 1)], "CB": [("BC", 0)], "CC": [("CC", 0)],
}
PREFIX = "Y1 Y2 H2 H1 Y0 Y4 H3 Y2 Y4 H3 H2 Y1 Y3 H2 H1 Y0"
MIDDLE = "Y2 Y6 Y7 H2 Y1 H2 H1 Y0 H3 Y2 H3 Y4 H2 Y1 H2 H1 Y0"
TAIL = "Y2 Y3 Y2 Y1 Y2 Y1 Y0 a0"
CREATE = "Y2 Y6 Y7 R1 a0 a0 a0 a0"
# The eight summands of D in G+26b, §6: these are the first seven.
# The eighth, tau^3 eta, is evaluated directly below.
REMOVE = [
    "Y0 Y3 Y4 a4 S", "Y0 Y3 Y4 Y3 Y2 R0", "Y0 Y2 a2 Y2 R0 Y1 l2",
    "Y0 Y1 Y2 Y1 Y2 R0 Y1 l2 E1", "Y0 Y1 Y0 Y1 Y2 Y1 Y1 l2",
    "Y0 a0 Y1 Y2 Y1 Y1 l2 E1", "Y0 a0 Y0 a0 Y0 l1",
]


def inversions(word):
    return sum(a > b for i, a in enumerate(word) for b in word[i+1:])


def shift(state):
    return int(state in ("ABC", "ACB", "BAC"))


def tripods(word, degree):
    """Coefficient of v^degree in the consecutive tripod tensor at word."""
    chunks = [word[j:j+3] for j in range(0, len(word), 3)]
    return int(all(s in PERMUTATIONS for s in chunks)
               and sum(map(inversions, chunks)) == degree)


def elementary(string):
    for token in string.split():
        if token == "S":
            yield from elementary("H2 H1 Y0")
            continue
        op, i = token[0], int(token[1:])
        if op == "R":
            yield from elementary(f"H{i+1} Y{i}")
        elif op == "E":  # E_i = y lambda at one-based slot i
            yield from elementary(f"Y{i-1} l{i}")
        else:
            yield op, i


def expand(state, string):
    """Sparse Laurent expansion with keys (output word, exponent of v)."""
    current = Counter({(state, 0): 1})
    for op, i in reversed(list(elementary(string))):
        following = Counter()
        # Merges l_i are one-based; Y, H and cup indices are zero-based.
        j = i-1 if op == "l" else i
        width = {"Y": 1, "H": 2, "a": 0, "l": 2}[op]
        for (word, degree), multiplicity in current.items():
            subword = word[j:j+width]
            if op == "Y":
                terms = SPLITS[subword]
            elif op == "H":
                terms = H[subword]
            elif op == "a":
                terms = CUP
            else:
                a, b = subword
                terms = [] if a == b else [(MERGES[subword], -int(a < b))]
            for output, increment in terms:
                key = word[:j] + output + word[j+width:], degree + increment
                following[key] += multiplicity
        current = following
    return current


def readouts(length):
    def dominant_balanced(word):
        counts = Counter()
        for letter in word:
            counts[letter] += 1
            if not counts["A"] >= counts["B"] >= counts["C"]:
                return False
        return len(set(counts[a] for a in LETTERS)) == 1

    return [w for letters in product(LETTERS, repeat=length)
            if dominant_balanced(w := "".join(letters))]


def check_prefix():
    omega = "ABC" * 4
    fourteen = {omega[:i] + pair + omega[i+3:]
                for i in range(0, 12, 3) for pair in ("ACB", "BAC")}
    fourteen.update(["AABACBBACBCC", "AABACBCBCABC", "AABBCCABCABC",
                     "ABCABABACBCC", "ABCABACBCABC", "ABCABCAABBCC"])
    expected_negative = {"ABC": {(w, -1): 1 for w in fourteen},
                         "ACB": {(omega, -1): 1}, "BAC": {(omega, -1): 1}}
    expected_negative["ABC"][omega, -2] = 1
    expected_row = {
        "ABC": {-2: 1, 0: 5, 2: 3}, "ACB": {-1: 1, 1: 4, 3: 1},
        "BAC": {-1: 1, 1: 4, 3: 1}, "BCA": {0: 1, 2: 1},
        "CAB": {0: 1, 2: 1}, "CBA": {1: 1},
    }
    for s in STATES:
        raw = expand(s, PREFIX)
        assert {key: v for key, v in raw.items() if key[1] < 0} == expected_negative.get(s, {})
        assert {d: v for (w, d), v in raw.items() if w == omega} == expected_row.get(s, {})
        # Gauged prefix (P-v tau^4 eta) Delta^(-1). At omega the
        # scalar column tau^4 contributes the sole unit constant.
        if s in PERMUTATIONS:
            for blocks in product(PERMUTATIONS, repeat=4):
                degree = 1 + inversions(s)-3 + sum(map(inversions, blocks))
                raw["".join(blocks), degree] -= 1
        assert all(d+shift(s) >= 0 for (_, d), v in raw.items() if v)
        assert raw[omega, -shift(s)] == 0
        if s == "AAA":
            assert {w: v for (w, d), v in raw.items() if d == 0 and v} == {"AABABBAACACC": 1}
    assert tripods(omega, 0) == 1


def capped(tensor, output, degree):
    """Apply eta to the first three outputs; eta(s)=v^(inv(s)-3)."""
    return sum(tensor[s + output, degree - inversions(s) + 3] for s in PERMUTATIONS)


def check_middle():
    words = readouts(9)
    assert len(words) == 42
    columns = {w: {} for w in words}
    create = expand("", CREATE)

    def bottom_star(w, d):
        # The scalar entry of the gauged middle map: v eta C - (v+v^-1) tau^3.
        return capped(create, w, d-1) - tripods(w, d-1) - tripods(w, d+1)

    for w in words:
        columns[w]["*"] = (create["ABC"+w, 1], bottom_star(w, 0))
    for s in STATES:
        middle = expand(s, MIDDLE)
        remove = sum((expand(s, t) for t in REMOVE), Counter())
        h = shift(s)
        for w in words:
            top = middle["ABC"+w, 1-h]
            bottom = capped(middle, w, -1-h) - remove[w, -h]
            if s in PERMUTATIONS:
                eta_degree = inversions(s)-3
                top -= create["ABC"+w, -h-eta_degree]
                bottom -= tripods(w, -h-eta_degree)  # eighth summand of D
                bottom -= bottom_star(w, -1-h-eta_degree)
            columns[w][s] = (top, bottom)
    expected = {"ABCABCABC": {"ABC": (0, 2), "*": (1, 0)}}
    for w in ("AABBACBCC", "AABCBCABC"):
        expected[w] = {"ABC": (0, 1)}
    for w in ("ABABACBCC", "ABACBCABC", "ABCAABBCC"):
        expected[w] = {"ABC": (1, 0)}
    for w in words:
        assert {s: col for s, col in columns[w].items() if any(col)} == expected.get(w, {}), w


def check_tail():
    tail = expand("", TAIL)
    words = readouts(6)
    assert len(words) == 5
    for w in words:
        assert all(tail[s+w, shift(s)] == 0 for s in STATES)
        assert capped(tail, w, -1) - tripods(w, 0) == 0
        active = tail["ABC"+w, 2], capped(tail, w, 0) - tripods(w, 1)
        assert active == {"ABCABC": (1, 0), "AABBCC": (0, 1)}.get(w, (0, 0)), w


if __name__ == "__main__":
    check_prefix()
    check_middle()
    check_tail()
    print("Verified the 27 prefix columns, 42 middle readouts and 5 terminal readouts.")
