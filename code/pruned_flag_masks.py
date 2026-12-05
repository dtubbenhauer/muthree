"""All defect-zero masks at x, pruning by the Bruhat interval of the suffix."""
from collections import defaultdict
from flag_masks import EXAMPLES, FOUR, FOUR_WORD, reduced, move, polynomial_form


def completable(p, x, suffix):
    # p^{-1}x must occur as a subword product of the remaining reduced word.
    inverse = [0] * (len(p)+1)
    for j, a in enumerate(p, 1):
        inverse[a] = j
    target = [inverse[a] for a in x]
    # The rightmost reduced subexpression criterion for Bruhat order.
    for i in reversed(suffix):
        if target[i] > target[i+1]:
            target[i], target[i+1] = target[i+1], target[i]
    return all(i == a for i, a in enumerate(target, 1))


def counted_masks(word, x, limit=50000, verbose=False):
    counts = {tuple(range(1, len(x)+1)): {0: (1, 0, 0, 0)}}
    for pos, i in enumerate(word):
        suffix = word[pos+1:]
        mark = 1 << pos
        active = {}
        after = defaultdict(dict)
        for p, states in counts.items():
            ascending = p[i] < p[i+1]
            for dest, delta, selected, u, d in (
                    (p, 1 if ascending else -1, 0, mark if ascending else 0, 0),
                    (move(p, i), 0, mark, 0, 0 if ascending else mark)):
                if dest not in active:
                    active[dest] = completable(dest, x, suffix)
                if not active[dest]:
                    continue
                block = after[dest]
                for defect, (count, a, b, c) in states.items():
                    final = defect + delta
                    if abs(final) > len(suffix):
                        continue
                    folded = block.get(final)
                    if folded:
                        block[final] = (count + folded[0], *folded[1:])
                    else:
                        block[final] = (count, a | selected, b | u, c | d)
        counts = after
        size = sum(map(len, counts.values()))
        if verbose:
            print(pos+1, len(counts), size, flush=True)
        if size > limit:
            raise RuntimeError(f"more than {limit} intermediate states after {pos+1} generators")
    return counts.get(x, {}).get(0, (0,0,0,0))


if __name__ == '__main__':
    from argparse import ArgumentParser
    opts = ArgumentParser(description=__doc__)
    opts.add_argument('--scalar', type=int, choices=(2,3,4), default=3)
    opts.add_argument('--limit', type=int, default=50000)
    opts.add_argument('--verbose', action='store_true')
    opts.add_argument('--max', action='store_true')
    a = opts.parse_args()
    if a.scalar in EXAMPLES:
        x, w = EXAMPLES[a.scalar]
        word = reduced(w, max if a.max else min)
    else:
        x,w = FOUR
        word = FOUR_WORD
    partial = tuple(range(1,len(w)+1))
    for i in word:
        assert partial[i] < partial[i+1]
        partial = move(partial, i)
    assert partial == w
    count, m, u, d = counted_masks(word, x, a.limit, a.verbose)
    print("word", tuple(i+1 for i in word))
    print("defect-zero masks", count, "D1 in first", d.bit_count())
    if a.scalar == 4:
        assert count == 1 and d == 0, "the published S18 word must have a unique no-D1 mask"
    if count == 1 and not d:
        print("U0 positions", [i+1 for i in range(len(word)) if u >> i & 1])
        scalar = polynomial_form(word,x,(m,u,d))
        print("intersection form", scalar)
        assert abs(scalar) == a.scalar
        if a.scalar == 4:
            assert scalar == 4
