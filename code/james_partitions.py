"""Compute the two partitions in the 17-flower James example in run-length form."""
from argparse import ArgumentParser
from math import comb

from chain_flag_labels import cuts


def conjugate_blocks(permutation, prime):
    """Return (part, multiplicity) for ((p-1) rho + t w0 rho)'."""
    size = len(permutation)
    inverse = [0]*size
    for position, value in enumerate(permutation, 1):
        inverse[value-1] = position
    # The i-th entry of t w0 rho is t^{-1}(i)-1, with 1-based indices.
    rows = [(prime-1)*(size-i-1) + inverse[i]-1 for i in range(size)] + [0]
    assert all(a >= b >= 0 for a,b in zip(rows,rows[1:]))
    beta = [rows[i]+size-1-i for i in range(size)]
    assert sorted(bead % prime for bead in beta) == list(range(size))
    assert sum(bead//prime for bead in beta) == comb(size,2)
    blocks = [(j, rows[j-1]-rows[j]) for j in range(size,0,-1) if rows[j-1]>rows[j]]
    assert sum(value*repeat for value,repeat in blocks) == prime*comb(size,2)
    parts = [value for value, count in blocks] + [0]
    assert all(earlier-later < prime for earlier,later in zip(parts,parts[1:]))
    return blocks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",help="print both permutations and compressed partitions")
    args = parser.parse_args()
    marks = "TBTBTBTTBTTBTBTB"
    prime = 3299
    example = next(z for z in cuts(marks) if z["aligned"])
    x,w = example["lower"],example["upper"]
    assert len(x) == len(w) == 81 and example["lengths"] == (81,283)
    assert example["upper_shape"] == [45,26,10]
    eta_x = conjugate_blocks(x,prime)
    eta_w = conjugate_blocks(w,prime)
    assert eta_x != eta_w
    print("p=3299, D=81, permutation lengths 81 and 283, upper shape (45,26,10).")
    print("Both partitions have empty p-core, block weight", comb(len(x),2),
          "and size", prime*comb(len(x),2))
    if args.full:
        print("x =", x, "\nw =", w)
        print("eta_x (part,multiplicity) =", eta_x)
        print("eta_w (part,multiplicity) =", eta_w)
