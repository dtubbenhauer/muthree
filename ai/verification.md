# Verification

[Theorem index](theorem-index.md) · [Proof map](proof_map.md)

The [recorded Lean replay](../code/Lean/reports/replay.txt) uses the [7 December 2026 source](../main.tex) and its [figures](../figures/). All manuscript line numbers in the registers refer to that version. The six theorems and 33 lemmas formalized relative to the stated mathematical inputs retain their numbers in the [current paper](../paper/main.tex). [Lemma 4I.1](paper.md#L:Optimal), on the square-root logarithmic scale for almost all primes, has a proof sketch in the manuscript. The formal assumptions include the identifications on the specific objects of the paper. The types of the declarations record the hypotheses needed at each step. [Assumptions](../code/Lean/ASSUMPTIONS.md) · [Coverage](../code/Lean/COVERAGE.tsv) · [Replay](../code/Lean/README.md)

In [Lemma 3G.2](paper.md#lem:polygon-closure), the prescribed outdegrees give level zero at every vertex. In [PolygonPairing.lean](../code/Lean/Applications/Applications/PolygonPairing.lean), `Polygon.exact_graph` proves exactness from these equalities and `Polygon.full_polygon` requires exactness.

For [Theorem 1D.1(b)](paper.md#cor:james), [JamesComparison.lean](../code/Lean/Applications/Applications/JamesComparison.lean) proves a strict inequality of decomposition numbers. The calculation of $A_{\eta_x,\eta_w}=1$ in [§4H](paper.md#proof-cor:james) lies outside the recorded replay.

| Headline result | Lean entry points |
| --- | --- |
| Integer pairings | [`UniversalBinary.integer_pairings`](../code/Lean/Applications/Applications/UniversalBinary.lean) |
| Fixed Schubert pair and modular characters | [`ManuscriptFlags.flags` and `ManuscriptFlags.james`](../code/Lean/Applications/Applications/ManuscriptFlags.lean) |
| Disk | [`HoneycombVerified.honeycomb`](../code/Lean/Applications/Applications/HoneycombVerified.lean) |
| Finite strip | [`Strip.ordinary_mu_pair`](../code/Lean/MuThree/StripKL.lean) |
| Affine coefficients | [First bound](../code/Lean/MuThree/AffineWindows.lean) · [Middle bound](../code/Lean/Applications/Applications/RealRates.lean) · [Mean-charge bound](../code/Lean/MuThree/AffineMain.lean) |

The example scripts reconstruct the cut permutations, finite local matrices, tensor contractions and charge data. Their input ranges and commands are listed in the [computation guide](../code/README.md) and [§8A](paper.md#section-8A).
