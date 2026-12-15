# Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

Tom Goertzen, Abel Lacabanne, Daniel Tubbenhauer and Pedro Vaz

[Complete paper in Markdown](ai/paper.md) · [Raw text on main](https://raw.githubusercontent.com/dtubbenhauer/muthree/main/ai/paper.md) · [Read by section](ai/sections/README.md) · [PDF](Hexagonal_webs.pdf) · [LaTeX](paper/main.tex)

Start with the seven-hexagon flower. Its red ring can be oriented in two ways, giving a scalar of absolute value two. Arranging flowers in a binary web realizes every integer $n\ge2$ as the full integral pairing of two foams, using $O(\log n)$ faces and legs. A common boundary cut gives two $4321$-avoiding permutations whose indicated $p$-canonical coefficient is one exactly at the prime divisors of $n$. Disk, strip and annular arrangements give three further coefficient bounds. [Introduction](ai/sections/section-1.md) · [Proof map](ai/proof_map.md)

The current source is [paper/main.tex](paper/main.tex). The root [main.tex](main.tex) is the 7 December version used for the [Lean replay](ai/verification.md).

## Where to look

| Question | Start here |
| --- | --- |
| What are the precise theorem statements, quantifiers and proof locations? | [All six theorems and 34 lemmas](ai/theorem-index.md) |
| How do I translate a picture into integers, shapes, or permutations? | [Diagram descriptions and sources](ai/diagrams.md) · [Worked example detecting 2 and 3](ai/paper.md#ex:intro-six) |
| Where do the integral pairing and the Bott–Samelson form enter? | [Generator argument](ai/paper.md#lem:pigments) · [Integral scalar comparison](ai/paper.md#proof-prop:local-primary-form) · [Every reduced word](ai/paper.md#cor:integral-local-intersection) |
| How do the disk and strip results differ? | [Disk and dual canonical multiplicities](ai/sections/section-5.md) · [Strip and ordinary finite KL coefficients](ai/sections/section-6.md) |
| Which degree is fixed in the cohomology bound? | [Affine coefficient estimates](ai/paper.md#thm:affine) · [Group cohomology and the order of choices](ai/paper.md#cor:affine) |
| What can I run? | [Example scripts](code/README.md) · [Verification guide](ai/verification.md) · [Formal hypotheses](code/Lean/ASSUMPTIONS.md) |
| Where are the machine-readable labels and source identities? | [Statement, figure and bibliography index with SHA-256 hashes](ai/index.json) |

[Notation and conventions](ai/notation.md) · [Proof map](ai/proof_map.md) · [Verification and assumptions](ai/verification.md)

The [finite mu companion](https://github.com/dtubbenhauer/mu) and [annular mu companion](https://github.com/dtubbenhauer/mutwo) develop the preceding constructions. The present manuscript’s references are [indexed by bibliography key](ai/sections/references.md).
