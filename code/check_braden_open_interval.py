"""Which first-flower intermediate orbit labels survive the three-column cutoff?

Run with standard Python 3. No input files or third-party packages are needed.
"""

from itertools import combinations, permutations


def bruhat_le(lower, upper):
    for size in range(1, len(lower)):
        if any(a > b for a, b in zip(sorted(lower[:size]), sorted(upper[:size]))):
            return False
    return True


def descents(word):
    return {index for index in range(1, len(word)) if word[index - 1] > word[index]}


def inverse(word):
    return tuple(word.index(i) + 1 for i in range(1, len(word) + 1))


def internal_indices(parts):
    block_ends = {sum(parts[:k]) for k in range(1, len(parts))}
    return set(range(1, sum(parts))) - block_ends


def contains_4321(word):
    return any(a > b > c > d for a, b, c, d in combinations(word, 4))


def main():
    weights = tuple(map(int, "221122112211"))
    half = len(weights) // 2
    left = internal_indices([3 - a for a in weights[:half]])
    right = internal_indices(list(reversed(weights[half:])))
    lower = tuple(map(int, "14327658"))
    upper = tuple(map(int, "46718235"))
    interval = [w for w in permutations(range(1, 9))
                if bruhat_le(lower, w) and bruhat_le(w, upper)]
    longest = [w for w in interval
               if left <= descents(inverse(w)) and right <= descents(w)]
    discarded = [w for w in longest if contains_4321(w)]
    print("Bruhat interval:", len(interval))
    print("Longest double-coset representatives:", len(longest))
    print("Representatives containing 4321:", len(discarded))
    print("Example:", "".join(map(str, discarded[0])))
    assert (len(interval), len(longest), len(discarded)) == (624, 159, 33)
    assert discarded[0] == tuple(map(int, "14328765"))


if __name__ == "__main__":
    main()
