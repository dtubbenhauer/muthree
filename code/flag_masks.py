"""Defect-zero subexpressions for the small flag examples.

The left and right halves of the word are enumerated from the two fixed
endpoints. This counts all masks, including all masks with D1.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from random import Random


def move(p, i):
    return p[:i] + (p[i+1], p[i]) + p[i+2:]


def reduced(p, chooser):
    word = []
    while any(a > b for a, b in zip(p, p[1:])):
        i = chooser([i for i in range(len(p) - 1) if p[i] > p[i+1]])
        p = move(p, i)
        word.append(i)
    return tuple(reversed(word))


def half_masks(word, start, backwards=False):
    states = [(start, 0, 0, 0, 0)]
    seq = list(enumerate(word))
    if backwards:
        seq.reverse()
    for bit, i in seq:
        nxt = []
        for p, defect, mask, ups, downs in states:
            ascending = p[i] < p[i+1]
            nxt.append((p, defect + (1 if ascending else -1), mask,
                        ups | ((1 << bit) if ascending else 0), downs))
            selected_down = ascending if backwards else not ascending
            nxt.append((move(p, i), defect, mask | (1 << bit), ups,
                        downs | ((1 << bit) if selected_down else 0)))
        states = nxt
    return states


def masks(word, x):
    half = len(word) // 2
    right = defaultdict(list)
    for p, d, m, u, t in half_masks(word[half:], x, True):
        right[p, -d].append((m << half, u << half, t << half))
    for p, d, m, u, t in half_masks(word[:half], tuple(range(1, len(x)+1))):
        for mm, uu, tt in right.get((p, d), ()):
            yield m | mm, u | uu, t | tt


def text(word, mask):
    selected, ups, downs = mask
    return ' '.join('D1' if downs >> i & 1 else 'U1' if selected >> i & 1
                    else 'U0' if ups >> i & 1 else 'D0' for i in range(len(word)))


def form_on_unique_leaf(word, x, mask):
    """Evaluate the He--Williamson form in the localized nil Hecke ring.

    x must be the longest element of a standard parabolic. All D factors
    lie in its support, so only D_x can contribute to delta_x. The desired
    D_x coefficient is homogeneous of degree zero. Distinct variable values
    X_j=j therefore recover its exact integral value.
    """
    selected, ups, downs = mask
    assert not downs
    identity = tuple(range(1, len(x)+1))
    parabolic = {i for i in range(len(x)-1) if x[i] > x[i+1]}
    den = prod(j - i for i in range(len(x)) for j in range(i+1, len(x))
               if x[i] > x[j])
    test = list(identity)
    start = 0
    for k in range(len(x)):
        if k not in parabolic:
            test[start:k+1] = reversed(test[start:k+1])
            start = k+1
    assert tuple(test) == x
    coeffs = {identity: Fraction(1)}
    for pos, i in enumerate(word):
        steps = defaultdict(Fraction)
        for p, coeff in coeffs.items():
            alpha = p[i] - p[i+1]
            if ups >> pos & 1:
                steps[p] += coeff * alpha
            else:
                assert i in parabolic
                value = coeff / alpha
                steps[p] += value
                steps[move(p, i)] -= value
        coeffs = {p: c for p, c in steps.items() if c}
    # At these variable values the leading delta_x coefficient of D_x is
    # the reciprocal of the positive product of inversion distances.
    return coeffs.get(x, Fraction()) * den


def polynomial_form(word, x, mask):
    """Apply the nil Hecke product to the top monomial of the parabolic.

    For x the longest element of its parabolic, every D_i is in that
    parabolic and the product has degree -length(x). Its expansion in
    the polynomial D basis is therefore an integer times D_x. The top
    monomial (given by the Lehmer code) is sent to 1 by D_x.
    """
    selected, ups, downs = mask
    assert not downs
    desc = {i for i in range(len(x)-1) if x[i] > x[i+1]}
    exponent = tuple(sum(v>w for w in x[j+1:]) for j,v in enumerate(x))
    polynomial = {exponent:1}
    assert len(word)-2*ups.bit_count()==sum(exponent)
    for pos in reversed(range(len(word))):
        i = word[pos]
        after = Counter()
        for e, coeff in polynomial.items():
            a,b = e[i:i+2]
            def add(s,t,k):
                after[e[:i]+(s,t)+e[i+2:]] += k*coeff
            if ups >> pos & 1:
                add(a+1,b,1)
                add(a,b+1,-1)
            else:
                assert i in desc
                for shift in range(abs(a-b)):
                    add(max(a,b)-1-shift,min(a,b)+shift,1 if a>b else -1)
        polynomial = {e:c for e,c in after.items() if c}
    assert not any(any(e) for e in polynomial)
    return polynomial.get((0,)*len(x),0)


EXAMPLES = {
    2: (tuple(map(int, "14327658")), tuple(map(int, "46718235"))),
    3: ((1,4,3,2,7,6,5,10,9,8,13,12,11),
        (4,6,7,1,10,12,2,13,3,8,9,11,5))
}

FOUR = ((3,2,1,6,5,4,9,8,7,12,11,10,15,14,13,18,17,16),
        (6,9,2,12,3,4,5,14,1,18,7,8,15,16,10,17,11,13))
FOUR_WORD = tuple(i-1 for i in
    (13,14,15,16,17,11,12,13,14,15,16,15,10,11,12,13,14,13,12,8,9,10,
     11,7,8,9,10,5,4,3,2,1,6,5,4,3,2,3,7,6,5,4,5,6,7,8))


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--prime', type=int, choices=(2, 3), default=3)
    parser.add_argument('--trials', type=int, default=6)
    options = parser.parse_args()
    x, w = EXAMPLES[options.prime]
    rng = Random(20261203)
    for j in range(options.trials):
        word = reduced(w, [min, max][j] if j < 2 else rng.choice)
        leaves = list(masks(word, x))
        if j == 0:
            assert len(leaves) == 1 and not leaves[0][2], "published word must have a unique no-D1 mask"
        print('word', tuple(i+1 for i in word), 'all', len(leaves),
              'no-D1', sum(t == 0 for m, u, t in leaves))
        if len(leaves) <= 5:
            for leaf in leaves:
                print(' ', text(word, leaf))
        if len(leaves) == 1 and not leaves[0][2]:
            a = form_on_unique_leaf(word, x, leaves[0])
            assert abs(a) == options.prime and polynomial_form(word,x,leaves[0])==a
            if j == 0:
                assert a == {2: 2, 3: -3}[options.prime]
            print('  integral intersection form', a)
