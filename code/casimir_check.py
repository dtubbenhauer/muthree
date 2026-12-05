"""Check the root-string moment and mean charge by two independent exact algorithms.

Run sage -python casimir_check.py [m ...]. Ordinary Kostka numbers are
calculated by horizontal-strip branching through partitions. The full
Kostka--Foulkes polynomial at zero uses Sage's fermionic formula.
The optional m>=5 cases check the string moment with ordinary numbers.
"""
import sys
from functools import lru_cache
from fractions import Fraction
from sage.all import QQ, PolynomialRing
from sage.combinat.sf.kfpoly import KostkaFoulkesPolynomial


@lru_cache(maxsize=None)
def horizontal_removals(shape,n):
    """All interlacing partitions obtained by removing a horizontal n-strip."""
    def select(i,left,prefix):
        if i==len(shape):
            if left==0:yield tuple(x for x in prefix if x)
            return
        lo=shape[i+1] if i+1<len(shape) else 0
        for d in range(min(left,shape[i]-lo)+1):
            yield from select(i+1,left-d,prefix+[shape[i]-d])
    return list(select(0,n,[]))


@lru_cache(maxsize=None)
def kostka(shape,content):
    if not content:return int(not shape)
    if len(shape)>len(content) or (shape and shape[0]<content[0]):return 0
    return sum(kostka(m,content[:-1]) for m in horizontal_removals(shape,content[-1]))


def check(m):
    n=2*m+1;a=n*(n-1)//2;c=m-1
    shape=tuple([2*c,2*c]+list(range(2*c-1,0,-1)))
    weights=[kostka(shape,tuple([c+j]+[c]*(n-2)+([c-j] if c>j else []))) for j in range(c+1)]
    q=[Fraction(v,weights[0]) for v in weights]
    s=sum(q[1:]);b=2*sum(j*q[j] for j in range(1,c+1))
    expr=Fraction(n+1,4)-Fraction(4*n-6,n*(n-1))
    assert b==expr and s*(s+1)<=b<=2*s*(s+1)
    if m<=4:
        t=PolynomialRing(QQ,'t').gen();poly=KostkaFoulkesPolynomial(list(shape),[c]*n,t)
        assert QQ((a*s).numerator)/((a*s).denominator)==poly.derivative()(1)/poly(1)
    print('N',n,'root multiplicities',weights,'mean charge',a*s,'mean K(K+1)',b,flush=True)


if __name__=='__main__':
    for m in map(int,sys.argv[1:] or [2,3,4]):check(m)
