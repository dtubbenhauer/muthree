"""Cross-check the selected subfamily against the full Kostka polynomial.

Run sage -python charge_sage.py [m ...]. Default cases are 2,3,4.
The full polynomial uses Sage's type-A fermionic (rigged partition)
implementation, independently of tableau reading and charge conventions.
"""
import sys
from sage.all import PolynomialRing, ZZ, prod
from sage.combinat.sf.kfpoly import KostkaFoulkesPolynomial


def check(m):
    n = 2*m+1
    shape = list(range(n-2, -2, -1))
    shape[0] -= 1
    shape[-1] += 1
    shape = [entry for entry in shape if entry]
    t = PolynomialRing(ZZ, 't').gen()
    content = [m-1]*n
    full = KostkaFoulkesPolynomial(shape, content, t)
    selected = t**(m*(m-1))*prod(1+(2**(s-2)-1)*t**(n-2*s) for s in range(3,m+1))
    assert all(c >= 0 for c in (full-selected).list())
    profile = [(d, selected[d], full[d]) for d in selected.exponents()]
    print('m',m,'shape',shape,'degrees',full.valuation(),full.degree(),
          'total',full(1),'(degree,selected,full)',profile,flush=True)


if __name__ == '__main__':
    for m in map(int,sys.argv[1:] or [2,3,4]):
        check(m)
