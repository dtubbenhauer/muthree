# Lean verification

This directory formalizes six theorems and 33 lemmas of *Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients* relative to the mathematical inputs in [ASSUMPTIONS.md](ASSUMPTIONS.md). The manuscript has one additional lemma, 4I.1, on the square-root scale for almost all primes. Its proof sketch is outside the Lean formalization.

[COVERAGE.tsv](COVERAGE.tsv) lists every theorem and lemma by printed number, TeX label, source line and status. [FIDELITY.tsv](FIDELITY.tsv) gives the Lean declaration names for the 39 formalized results. The four chapter registers describe their quantifiers, external inputs and worked examples. Source locations refer to the [manuscript](../../main.tex).

The [release replay report](reports/replay.txt) gives the results for this manuscript.

## Replay

Use Python 3.10 or later, Poppler's `pdftocairo`, and Lean with Lake. Both projects pin Lean `v4.22.0-rc2`. The application project pins mathlib at `49af9b7fd7e19db08a946b5bd08d1a5bc39dfd3d`. On a fresh installation, Lake needs network access to obtain the pinned dependencies. From the repository root, run

```sh
sh code/Lean/verify_lean.sh
```

The default command checks the manuscript and finite data, builds both projects, runs their audit files, and checks the declarations listed in the index. It fails if any statement in the 39-result inventory has an open or partial proof. The source check also fails if the manuscript differs from the pinned version or a numbered result is omitted. Lemma 4I.1 is identified explicitly in the output.

| Command from the repository root | What it checks |
| --- | --- |
| `sh code/Lean/verify_lean.sh --source-only` | Manuscript index and scope, source imports, companion checksums, mathlib pin, two vector drawings, ribbon graphs, transfer data and strip pieces. Requires Python and Poppler. |
| `sh code/Lean/verify_lean.sh --core-only` | Source index, core data, the Std project, its import audit and its indexed declarations. |
| `sh code/Lean/verify_lean.sh` | Full source and proof replay, including the mathlib application and both axiom audits. |

The core entry point is [MuThree.lean](MuThree.lean). The application entry point is [Applications/Applications.lean](Applications/Applications.lean). For a single declaration, use its project directory after a successful build, for example

```sh
cd code/Lean
printf '%s\n' 'import MuThree' '#print axioms MuThree.Strip.ordinary_mu_pair' | lake env lean --stdin
```

`WebMu/` contains the imported finite mu companion sources and `Applications/Guralnick/` the imported affine companion sources. Their file hashes are checked against `tools/companion.sha256` and `Applications/companion.sha256`. Both projects can be built without separate companion checkouts.
