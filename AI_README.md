# Reading guide

This repository accompanies **Hexagonal webs, Schubert torsion and
Kazhdan–Lusztig coefficients** by Tom Goertzen, Abel Lacabanne,
Daniel Tubbenhauer and Pedro Vaz.

[Complete paper in Markdown](ai/paper.md) · [Theorem index](ai/theorem-index.md) ·
[Diagram descriptions](ai/diagrams.md) · [PDF](Hexagonal_webs.pdf) · [LaTeX](main.tex)

## Follow the construction

| Question | Where to read |
| --- | --- |
| Why does one flower give two? | Section 2 gives the two orientations and computes the integral pairing. |
| How does the construction make an arbitrary integer? | Section 3 passes from chains to the operations $h\mapsto 2h$ and $h\mapsto h+1$ in Section 3G. |
| How do the webs give Schubert labels? | Section 4 reads the two permutations from a cut and follows the pairing to local intersection forms. |
| Where do the canonical-basis bounds come from? | Sections 5 and 6 use honeycomb projectors and a strip with a repeatable middle block. |
| How do the annular webs give cohomology bounds? | Section 7 reads affine permutations from winding, counts tableaux, and applies the resulting coefficient bounds to group cohomology. |
| Where are the finite calculations? | Section 8 and the appendices explain the tables and checks. [Computations](code/README.md) gives runnable commands. |

## Notation to keep in view

- $W$ is the web and $R$ its matching. The degree-zero foams $p$ and $i$
  give the composite $pi$ on $R$.
- $x$ is the permutation read from $R$, and $w$ is the one read from $W$.
  The boundary cut enters the definition of both.
- $[\underline H_x]\,{}^p\underline H_w$ extracts an ordinary basis
  coefficient from a $p$-canonical basis element.
- In Section 7, $N=2m+1$, $C_m$ is the permutation read from the annular
  web, and the coefficients of $h_C(v)$ encode ordinary affine KL coefficients.

The integer in the integral local form, the prime divisors detected by
ordinary integral intersection cohomology, and the reduction multiplicities
for a fixed Schubert variety are three different statements. The
[theorem index](ai/theorem-index.md) gives the corresponding precise claims.
