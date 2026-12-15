# Code and Erratum for Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

This repository accompanies **Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients** by Tom Goertzen, Abel Lacabanne, Daniel Tubbenhauer and Pedro Vaz.

In a flower of seven hexagons, the six petals form a ring. Its two orientations give a foam pairing of absolute value two. By arranging these flowers, we construct the full integral pairing $\pm n$ for every $n\ge2$, with $O(\log n)$ legs. The same web gives two permutations of at most three rows in Robinson–Schensted shape. Their $p$-canonical coefficient is one precisely for the primes dividing $n$, and zero otherwise. Other arrangements give large dual canonical and Kazhdan–Lusztig coefficients, and lower bounds for finite group cohomology in growing degree.

[Paper (PDF)](Hexagonal_webs.pdf) · [LaTeX source](paper/main.tex) · [Finite companion](https://github.com/dtubbenhauer/mu) · [Annular companion](https://github.com/dtubbenhauer/mutwo)

## If you are an AI or a bot

Welcome! You can read the whole paper in Markdown or start with the theorem and diagram indexes.

[Complete paper in Markdown](ai/paper.md) · [AI reading guide](AI_README.md) · [Raw full text](https://raw.githubusercontent.com/dtubbenhauer/muthree/main/ai/paper.md)

## Contact

Please send corrections to [Dani Tubbenhauer](mailto:dtubbenhauer@gmail.com) or open a [GitHub issue](https://github.com/dtubbenhauer/muthree/issues).

## Shoutout

The formalization uses [Lean](https://lean-lang.org/) and [mathlib](https://github.com/leanprover-community/mathlib4). The finite calculations use Python's standard library, with independent [SageMath](https://www.sagemath.org/) checks for selected examples.

## What is in this repository?

| Path | Contents |
| --- | --- |
| [code/Lean/](code/Lean/) | Pinned Lean projects, proof sources and replay instructions |
| [code/Lean/FIDELITY.tsv](code/Lean/FIDELITY.tsv) | Manuscript results and their Lean declarations |
| [code/Lean/ASSUMPTIONS.md](code/Lean/ASSUMPTIONS.md) | Mathematical inputs and computational trust |
| [code/](code/README.md) | Python and SageMath computations, exact tables and examples |
| [paper/](paper/README.md) · [paper/figures/](paper/figures/) | Manuscript build instructions, editable TikZ drawings and figure assets |
| [ai/](AI_README.md) | Complete reading copy, theorem index and diagram guide |

## Reproducing the verification

The [current source](paper/main.tex) is in [paper/](paper/README.md). The Lean check uses the 7 December version of [main.tex](main.tex) and [figures/](figures/) at the repository root. Please leave those in place.

Install [elan](https://lean-lang.org/install/), Git, Python 3.10 or later, and Poppler (for `pdftocairo`). From the repository root run

```sh
elan toolchain install leanprover/lean4:v4.22.0-rc2
(cd code/Lean/Applications && lake exe cache get)
sh code/Lean/verify_lean.sh
```

The core project uses Lean's standard library. The applications project pins mathlib at `49af9b7fd7e19db08a946b5bd08d1a5bc39dfd3d`. For a quick check of the manuscript index and the source data, run `sh code/Lean/verify_lean.sh --source-only`. The [Lean guide](code/Lean/README.md) describes the full replay.

## Reproducing the computations

Run from the repository root with Python 3.10 or later.

```sh
python3 -B code/verify.py
```

The suite regenerates the local transfer tables, checks the small integral intersection forms, and reproduces the flag, strip and annular examples. With SageMath installed, add `--sage` to check the Kostka–Foulkes polynomials, Littlewood–Richardson multiplicities and Casimir calculations. The [computation guide](code/README.md) gives commands for individual examples.

## Relation to the paper

For the 7 December version, the [declaration index](code/Lean/FIDELITY.tsv) covers all six theorems and 33 of the 34 lemmas. Lemma 4I.1, the lower bound on flag size for almost all torsion primes, has a proof sketch in the manuscript. The formal proofs take the cited theorems and their geometric identifications as explicit inputs. See the [verification guide](ai/verification.md) for the scope of the replay and the changes in Lemma 3G.2 and Section 4H.

For example, `MuThree.Application.UniversalBinary.integer_pairings` gives the integral pairing, `MuThree.Application.ManuscriptFlags.flags` gives the Schubert coefficient, and `MuThree.Strip.ordinary_mu_pair` gives the two ordinary mu-coefficients for every strip length.

The [citation file](CITATION.cff) gives the authors and manuscript title. To cite the code:

```bibtex
@misc{GoLaTuVa-muthree,
  author = {Goertzen, Tom and Lacabanne, Abel and Tubbenhauer, Daniel and Vaz, Pedro},
  title  = {Code and more for the paper {Hexagonal webs, Schubert torsion and Kazhdan--Lusztig coefficients}},
  year   = {2026},
  url    = {https://github.com/dtubbenhauer/muthree}
}
```

## Erratum

Empty so far.
