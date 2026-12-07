# Figures

The [paper](../Hexagonal_webs.pdf) shows the numbered figures as assembled. The [diagram guide](../ai/diagrams.md) lists them in reading order. This directory holds the editable TikZ drawings, vector PDFs and image assets. Some figures combine several files. In [main.tex](../main.tex), Figure 34 adds the boundary-reading arrows and Figure 37 labels the exceptional faces on the annular strips.

To build the figures with their captions, run the following from the repository root with TeX Live and `latexmk` installed.

```sh
latexmk -pdf -jobname=Hexagonal_webs -interaction=nonstopmode -halt-on-error main.tex
```

## Check the generated drawings

From the repository root, run

```sh
python3 -B code/verify.py
```

The [verification script](../code/verify.py) redraws the two panels of Figure 22, [the red graph](binary13-red.tex) and [its web](binary13-web.tex), and the [strata in Figure 27](layered-strata.tex). It compares all three files byte for byte with the copies here.
