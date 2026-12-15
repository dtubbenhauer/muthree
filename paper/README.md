# Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

Tom Goertzen, Abel Lacabanne, Daniel Tubbenhauer and Pedro Vaz

[Download the paper](../Hexagonal_webs.pdf) · [LaTeX source](main.tex) · [Read in Markdown](../ai/paper.md)

![The daffodil, the seven-hexagon web and its three-row Young diagram](../figures/flower-overview.png)

## Build the manuscript

From the repository root, with TeX Live, pdfLaTeX, scalable Computer Modern fonts, TikZ and `latexmk` installed, run

```sh
cd paper
latexmk -pdf -jobname=Hexagonal_webs -interaction=nonstopmode -halt-on-error main.tex
```

This writes `paper/Hexagonal_webs.pdf` from [main.tex](main.tex). The bibliography is embedded in the source. The TikZ drawings, vector figures and daffodil image are in [figures/](figures/).

The [source](../main.tex) and [figures](../figures/) at the repository root belong to the 7 December [Lean replay](../ai/verification.md). In [Lemma 3G.2](../ai/paper.md#lem:polygon-closure) the current paper requires an orientation with the prescribed outdegrees. This is the condition already used in the formalization.
