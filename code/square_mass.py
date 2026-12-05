"""Check the six-state first-order transfer identity for the all-top chain.

Run alongside double_transfer.py. Only elementary planar sl3 reductions
are used. The script tensor_mass.py is an independent single-web check.
"""
from double_transfer import transfer, full_transfer, evaluate


def apply(A,z):
    return tuple(sum(a*b for a,b in zip(row,z)) for row in A)


def dot(l,r):
    return sum(a*b for a,b in zip(l,r))


def certify():
    states,*_=transfer()
    left,cell,terminal=full_transfer(states)
    s=[5,4,4,6,3,3]
    def left_row(d):
        return tuple(left[w][s[i]-2*d] for i,w in enumerate(states))
    def matrix(d):
        return [[cell[w,'T'][v][6+s[j]-s[i]-2*d] for j,v in enumerate(states)] for i,w in enumerate(states)]
    def right_col(d):
        return tuple(terminal[w,'T'][18-s[i]-2*d] for i,w in enumerate(states))
    l,L=left_row(0),left_row(1)
    C,D=matrix(0),matrix(1)
    r,R=right_col(0),right_col(1)
    assert l==(1,9,9,1,11,11)
    assert r==apply(C,r)==(1,0,0,1,0,0)
    assert dot(L,r)+dot(l,R)==209
    g=tuple(a-b+c for a,b,c in zip(apply(C,R),R,apply(D,r)))
    assert g==(61,0,26,62,0,0)
    h=(2,0,1,2,0,0)
    assert all(a-b==52*c for a,b,c in zip(apply(C,g),g,h))
    assert all(a==3*b for a,b in zip(apply(C,h),h))
    assert dot(l,h)==13 and dot(l,g)==357
    for n in range(1,9):
        full=evaluate('T'*(n-1),left,cell,terminal)
        b=6*n+6
        assert full[b-2]==(80 if n==1 else 169*3**(n-2)+19*n+2)
        mixed=8*n+5
        matching=3*n+3
        forks=3*n+3
        mass=full[b-2]-2*mixed+matching+forks
        assert mass==(66 if n==1 else 169*3**(n-2)+9*n-2)
        print(f'{n} flowers: unshifted double {full[b-2]}, all-positive sum of squared ordinary mu {mass}')


if __name__=='__main__':certify()
