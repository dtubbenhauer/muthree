"""Read the lower strata in the common Schubert variety from binary web labels."""
from argparse import ArgumentParser
from pathlib import Path

from binary_flags import bruhat_leq, flags
from check_first_flags import length


def reverse_triples(k):
    return [entry for triple in reversed(range(k))
            for entry in range(3*triple+1, 3*triple+4)]


def standardize(word):
    rank = {entry: j for j, entry in enumerate(sorted(word), 1)}
    return [rank[entry] for entry in word]


def dual_label(word):
    position = {value: i for i, value in enumerate(word, 1)}
    return [position[j] for j in range(len(word), 0, -1)]


def padded_label(n, k):
    x, w, _ = flags(n)
    upper = reverse_triples(k)
    start = len(upper) - len(x)
    if start < 0:
        raise ValueError(f"The n={n} web needs flag size {len(x)}, exceeding {3*k}.")
    suffix = upper[start:]
    assert standardize(suffix) == dual_label(x)
    unused = sorted(suffix)
    lower = upper[:start] + [unused[rank-1] for rank in dual_label(w)]
    assert bruhat_leq(lower, upper) and lower != upper
    assert length(upper)-length(lower) == length(w)-length(x)
    return lower, upper, start


def write_figure(path):
    k = 5
    upper = reverse_triples(k)
    first, _, prefix_one = padded_label(2,k)
    second, _, prefix_two = padded_label(3,k)
    panels = [(upper, 0, r"b_5"), (first, prefix_one, r"z_{2,5}"),
              (second, prefix_two, r"z_{3,5}")]
    lines = [r"\begin{tikzpicture}[x=.18cm,y=.18cm]"]
    for panel, (word, prefix, label) in enumerate(panels):
        lines.append(r"\begin{scope}[xshift=%scm]" % (panel*3.6))
        if prefix:
            lines.append(r"\fill[flowerice] (0,0) rectangle (%s,15);" % prefix)
        lines.append(r"\draw[step=1,gray!25,line width=.13pt] (0,0) grid (15,15);")
        for i, value in enumerate(word):
            color = "flowerblue" if i < prefix else "black"
            lines.append(r"\fill[%s] (%.1f,%.1f) circle[radius=1.35pt];" %
                         (color, i+.5, value-.5))
        if prefix:
            lines.append(r"\draw[flowerblue,densely dashed] (%s,0)--(%s,15);" %
                         (prefix,prefix))
        lines.append(r"\node[below] at (7.5,-.3) {$%s$};" % label)
        lines.append(r"\end{scope}")
    path.write_text("\n".join(lines+[r"\end{tikzpicture}",""]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, default=12)
    parser.add_argument("--values", nargs="+", type=int, default=list(range(2,10)))
    parser.add_argument("--full", action="store_true", help="print the common upper and each lower permutation")
    parser.add_argument("--figure", type=Path, help="regenerate the three displayed permutations")
    args = parser.parse_args()
    for n in args.values:
        lower, upper, prefix = padded_label(n,args.k)
        print(f"n={n}, common prefix {prefix}, length gap {length(upper)-length(lower)}")
        if args.full:
            print("z =", lower)
            print("b =", upper)
    if args.figure:
        write_figure(args.figure)
