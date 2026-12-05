"""Certify the scalars and flag sizes of the two explicit James examples."""
from math import comb, isqrt


def continuant(digits):
    previous, current = 0, 1
    for digit in digits:
        previous, current = current, digit * current + previous
    return current


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def main():
    flowers = 45
    digits = [2] + [1] * 42 + [2]
    p = continuant(digits)
    assert sum(digits) - 1 == flowers
    assert p == fibonacci(47) == 2971215073
    assert all(p % d for d in range(2, isqrt(p) + 1))
    pairs = 3 * (flowers+1)
    slots = 3 * pairs
    williamson = 3*(flowers+1) + 5
    sink = 3*pairs//2
    equioriented = slots**2//3
    assert (williamson, sink, equioriented) == (143, 207, 57132)
    assert comb(sink,2) == 21321 < p
    assert comb(equioriented,2) == 1632004146 < p
    print(f"F47 = {p} is prime (trial division through {isqrt(p)}).")
    print(f"Flag sizes: Williamson {williamson}, signed sink {sink}, all-positive equioriented {equioriented}.")

    marks = "TBTBTBTTBTTBTBTB"
    x, y = (1, 2) if marks[0] == "T" else (2, 1)
    for mark in marks[1:-1]:
        x, y = (x, x+y) if mark == "T" else (x+y, y)
    scalar = 2*x+y if marks[-1] == "T" else x+2*y
    flag_size = 3*(3*(len(marks)+2))//2
    assert (scalar, flag_size) == (3299, 81)
    assert all(scalar % d for d in range(2, isqrt(scalar)+1))
    assert comb(flag_size, 2) == 3240 < scalar
    print(f"17 flowers: prime {scalar}, flag size {flag_size}, symmetric group degree {scalar*comb(flag_size, 2)}.")


if __name__ == "__main__":
    main()
