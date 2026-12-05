"""Verify the staircase-band LR identity and the lowest spherical coefficients.

Run sage -python skew_band_check.py. The LR computations use lrcoef and
an independent standard skew-tableau count in Sage; the full Kostka
polynomial is computed by the fermionic formula.
"""
from math import factorial
from sage.all import Partitions, Partition, ZZ, PolynomialRing, SkewPartition, StandardSkewTableaux
from sage.libs.lrcalc.lrcalc import lrcoef
from sage.combinat.sf.kfpoly import KostkaFoulkesPolynomial

def test(m,h):
    n=2*m+1;c=m-1
    gam=Partition([c]+list(range(c,0,-1))); k=sum(gam)
    lam=list(gam)+[0]+[-x for x in reversed(gam)]
    lam_shift=Partition([i+c for i in lam])
    mu=Partition([u+h for u in gam]); s=m*h
    outer=Partition([u+c for u in mu]+[c]*(n-len(mu)))
    mult=lrcoef(outer,lam_shift,mu)
    lr=[(t,lrcoef(mu,gam,t)) for t in Partitions(s)]
    assert sum(x*x for _,x in lr)==mult
    f=StandardSkewTableaux(SkewPartition([mu,gam])).cardinality()
    assert sum(t.dimension()*x for t,x in lr)==f
    assert f>=factorial(m)**h//m and f*f<=factorial(s)*mult
    t=PolynomialRing(ZZ,'t').gen();poly=KostkaFoulkesPolynomial(lam_shift,[c]*n,t)
    assert poly.valuation()==k and list(poly)[k:k+3]==[1,m-1,(m-1)**2]
    print('m,h',m,h,'first degree, first 3 coefficients',k,[poly[k+i] for i in range(3)],
          'band multiplicity',mult,'standardizations',f,flush=True)

if __name__=='__main__':
    for m,h in ((2,2),(3,2),(4,1)):test(m,h)
