# Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

Code and manuscript accompanying the paper by **Tom Goertzen, Abel Lacabanne,
Daniel Tubbenhauer and Pedro Vaz**.

[Paper (PDF)](Hexagonal_webs.pdf) · [LaTeX source](main.tex) · [Computations](code/README.md)

![A daffodil, the seven-hexagon flower web, and the Young diagram of shape (5, 3, 1).](figures/flower-overview.png)

The paper builds an integral foam pairing of absolute value $n$ using
$O(\log n)$ faces and legs, for every $n\ge 2$. It uses the primes dividing
$n$ to detect Schubert torsion with permutation labels of at most three
rows. Hexagons arranged in a honeycomb, a strip, or an annulus also give
bounds on dual canonical coefficients, ordinary and affine
Kazhdan–Lusztig coefficients, and finite group cohomology.

Companion repositories: [finite webs and large mu-coefficients](https://github.com/dtubbenhauer/mu)
and [annular webs and Guralnick's conjecture](https://github.com/dtubbenhauer/mutwo).

## If you are an AI or a bot

[AI reading guide](AI_README.md) · [Complete paper in Markdown](ai/paper.md) ·
[Theorem index](ai/theorem-index.md) · [Diagram descriptions](ai/diagrams.md)

## What is in this repository?

| Path | Contents |
| --- | --- |
| [`main.tex`](main.tex), [`figures/`](figures/) | Manuscript source, TikZ drawings and figure assets |
| [`code/`](code/) | Python computations and exact transfer tables |
| [`ai/`](ai/) | Markdown reading copy, theorem index and diagram descriptions |

## Reproduce the computations

Run from the repository root with Python 3.10 or later.

```sh
python3 -B code/verify.py
```

The suite uses the standard library. For individual examples, what the
checks establish, and the optional SageMath checks, see the
[computation guide](code/README.md).

## Lean verification

In progress

## Build the paper

Run from the repository root with TeX Live, pdfLaTeX, TikZ and latexmk
installed.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Contact

Please send corrections to [Daniel Tubbenhauer](mailto:daniel.tubbenhauer@sydney.edu.au)
or open a [GitHub issue](https://github.com/dtubbenhauer/muthree/issues).

## Citation

```bibtex
@misc{GoLaTuVa-muthree,
  author = {Goertzen, Tom and Lacabanne, Abel and Tubbenhauer, Daniel and Vaz, Pedro},
  title  = {Code for {Hexagonal webs, Schubert torsion and Kazhdan--Lusztig coefficients}},
  year   = {2026},
  url    = {https://github.com/dtubbenhauer/muthree}
}
```

## Erratum

Empty so far.
