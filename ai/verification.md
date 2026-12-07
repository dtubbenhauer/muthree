# Verification


[Theorem index](theorem-index.md) · [Proof map](proof_map.md)

The Lean projects encode the six theorems and 33 lemmas relative to the cited mathematical inputs. [Lemma 4I.1](paper.md#L:Optimal), on the square-root logarithmic scale for almost all primes, has a proof sketch in the manuscript. The formal assumptions include the identifications on the specific objects of the paper. The types of the declarations record the hypotheses needed at each step. [Assumptions](../code/Lean/ASSUMPTIONS.md) · [Coverage](../code/Lean/COVERAGE.tsv) · [Replay](../code/Lean/README.md)

| Headline result | Lean entry points |
| --- | --- |
| Integer pairings | [`UniversalBinary.integer_pairings`](../code/Lean/Applications/Applications/UniversalBinary.lean) |
| Fixed Schubert pair and modular characters | [`ManuscriptFlags.flags` and `ManuscriptFlags.james`](../code/Lean/Applications/Applications/ManuscriptFlags.lean) |
| Disk | [`HoneycombVerified.honeycomb`](../code/Lean/Applications/Applications/HoneycombVerified.lean) |
| Finite strip | [`Strip.ordinary_mu_pair`](../code/Lean/MuThree/StripKL.lean) |
| Affine coefficients | [First bound](../code/Lean/MuThree/AffineWindows.lean) · [Middle bound](../code/Lean/Applications/Applications/RealRates.lean) · [Mean-charge bound](../code/Lean/MuThree/AffineMain.lean) |

The example scripts reconstruct the cut permutations, finite local matrices, tensor contractions and charge data. Their input ranges and commands are listed in the [computation guide](../code/README.md) and [§8A](paper.md#section-8A).
