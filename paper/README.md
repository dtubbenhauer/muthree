# Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

Tom Goertzen, Abel Lacabanne, Daniel Tubbenhauer and Pedro Vaz

[Download the paper](../Hexagonal_webs.pdf) · [LaTeX source](../main.tex) · [Read in Markdown](../ai/paper.md)

![The daffodil, the seven-hexagon web and its three-row Young diagram](../figures/flower-overview.png)

## Build the manuscript

From the repository root, with TeX Live, pdfLaTeX, scalable Computer Modern fonts, TikZ and `latexmk` installed, run

```sh
latexmk -pdf -jobname=Hexagonal_webs -interaction=nonstopmode -halt-on-error main.tex
```

The command rebuilds the published PDF from [main.tex](../main.tex). The bibliography is embedded in the source. The TikZ drawings, vector figures and daffodil image are in [figures/](../figures/).
