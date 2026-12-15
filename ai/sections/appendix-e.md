[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=58)

<a name="app:plain-summary"></a> <a name="section-E"></a>

## Appendix E. A quick summary of the arguments

- *Count orientations.* Reduce $U$ to its matching $R$ by $h$ and let $i$ be its reflection. The calculation is essentially Robert's ([Rob15](../paper.md#ref-Rob15), Lemmas 3.20–3.23). The two resolutions at a red edge give its two arrow directions, with a dot at the head. A term survives when every selected $2k$-gon sends out $k-2$ arrows. This leaves two dots on a sphere, one on a digon and none on a square, so every surviving term gives $\operatorname{id}_R$ with the same sign.

- *Prescribe the count.* Keep two counts at a cut, one for each direction of the top rail. An extra hexagon sends $(s,1)$ to $(2s,1)$, a bottom-marked rung sends it to $(s+1,1)$, and closing gives $s+2$. So we read $n-2$ in binary, doubling for each new bit and adding one when it is $1$. Each move costs only a few legs. The trick in [Section 3G](../paper.md#sub:binary) is to realize these moves in a web while keeping the red graph minimal. One and two flowers take care of $2$ and $3$.

- *Check the integral pairing.* The leading term of the bracket of the mixed closure gives rank one in degree zero in both directions. The point is to show that our two foams actually generate over $\mathbb{Z}$. We choose three colors so that each local evaluation is a unit, which forces $h$ and $i$ to be primitive (see [Lemma 3D.1](../paper.md#lem:pigments)). The full pairing is then $\pm n$.

- *Pass to flags.* The foams have done the counting. The route through cyclotomic KLR projectives and parity sheaves is essentially in the literature, see e.g. ([JW17](../paper.md#ref-JW17), [L+15](../paper.md#ref-LQR15), [M+14](../paper.md#ref-MPT14), [Wil14](../paper.md#ref-Wil14)). In [Section 4](../paper.md#sec:flags) we check that the comparison works integrally and follow the two labels all the way to full flags. With the cut and orientation chosen in the proof of [Theorem 1C.1](../paper.md#thm:flags), the $2r$ legs give flag size $D=\lfloor3r/2\rfloor$. The tableau rule gives labels $x<w$ for the matching and its rational complement. Both RSK shapes have at most three rows. If $p\mid n$, the matching disappears modulo $p$ and comes back once when we lift the indecomposable at $w$ to characteristic zero. If $p\nmid n$, it already splits off over $\mathbb{Z}_p$. Thus $[\underline{H}_x]{}^p\underline{H}_w=\mathbf{1}_{p\mid n}$.

  The middle Bott–Samelson form at $x$ even remembers the whole integer, through a $\mathbb{Z}/n\mathbb{Z}$ summand in its cokernel (see [Lemma 4F.2](../paper.md#cor:integral-local-intersection)). From here we follow Williamson. Every prime dividing $n$ gives Schubert torsion ([Wil14](../paper.md#ref-Wil14), proof of Theorem 3.7). Taking $n=p$ gives flag size $O(\log p)$ and counterexamples to both the Lusztig and James bounds for sufficiently large $p$ ([Wil17](../paper.md#ref-Wil17), Proposition 7.2 and §8).

- *Rearrange the flowers.* In the disk, each of $k$ disjoint flowers gives a choice of projector or complement. The work is to show that all $2^k$ products survive. A color switch inside each flower, with the exterior fixed, does this (see [Lemma 5A.1](../paper.md#lem:packing-projectors)). There are only exponentially many labels in the number of legs, but quadratically many flowers, so some shifted summand has to occur many times.

  In the strip, we use the cut basis of ([G+26c](../paper.md#ref-G26b)). The calculation is to make the dual canonical correction and see that only two states matter in degree one. Each block switches the state, and two blocks double the coefficient. This tells us which terminal word carries the nonzero $\mu$-coefficient.

  On the annulus, the windings give $C_m$. The spherical formula and the passage to cohomology come from the literature ([NR03](../paper.md#ref-NR03), [Lüb20](../paper.md#ref-Lue20), [B+01](../paper.md#ref-BNP01)). We find many tableaux of the same low charge and carry their count to $C_m$ by finite Weyl group averaging. If $A$ tableaux have charge $j$, this gives $[v^d]h_{C_m}\ge A/N!$ for some $1\le d\le 2j+\binom{N}{2}$, where $N=2m+1$ and $h_{C_m}$ is the KL polynomial at $w_0,C_m$ in the grading variable $v$. For sufficiently large primes this coefficient is a degree-$d$ cohomology dimension.

[Drawing](../../Hexagonal_webs.pdf#page=59) · [TeX](../../paper/main.tex#L5482)

*Dictionary for a binary web $U=W_n^{\mathrm{b}}$ with an aligned cut.* Number the legs clockwise from the cut. The boundary weight $\nu_j$ is $1$ at a positive leg and $2$ at a negative leg.

| **Webs and foams** | **Cyclotomic KLR projectives** | **Soergel bimodules and flags** |
| --- | --- | --- |
| $2r$ signed legs in matched pairs | Type $A_{2r-1}$, $\Lambda=3\omega_r$. The middle vertex has dimension $D=\beta_r$. | Flags in dimension $D=3r-\sum_{j=1}^r\nu_j$. The Weyl group is $S_D$. |
| The $34$-leg web $W_6^{\mathrm{b}}$ | Type $A_{33}$, $\beta_{17}=25$ at this cut | $S_{25}$, of type $A_{24}$ |
| Matching $R$ and the rational complement of $R$ in $U$ | Indecomposable projectives labeled by the tableaux $T(R)$ and $T(U)$ | Indecomposable bimodules $B_x,B_w$ over $\mathbb{Q}$, with $x=w_{T(R)}$, $w=w_{T(U)}$. |
| The pairing $\pm n$ loses rank modulo $p\mid n$. | The lift of the modular projective at $T(U)$ contains the rational projective at $T(R)$ once. | The middle Bott–Samelson form at $x$ has a $\mathbb{Z}/n\mathbb{Z}$ summand in its cokernel. The character gives $[\underline{H}_x]{}^p\underline{H}_w=1$. |
