# Computations

Run commands from the repository root. The [paper](../Hexagonal_webs.pdf)
explains the constructions in Sections 2–7 and the scope of the checks in
Section 8.

The two JSON tables are exact local data used in the proofs. The scripts
also compute particular webs, permutation labels, local intersection
forms, and charge examples. The uniform implications are proved in the
manuscript.

## Reproduce the computations

The main suite uses Python 3.10 or later and its standard library. Run with assertions enabled. The second command also runs the independent SageMath checks of the full Kostka–Foulkes polynomials, root multiplicities and Littlewood–Richardson calculations. These checks were developed with SageMath 10.4.

```sh
python3 -B code/verify.py
python3 -B code/verify.py --sage
```

The suite creates temporary copies of the two Laurent tables and checks their integer coefficients against `code/binary-double-tables.json` and `code/single-cell-tables.json`. A second graph reducer changes the gluing and the order of face resolutions and compares every coefficient of both binary transfer matrices and both caps. The suite also checks the inequalities and leading transitions used for arbitrary binary words. It regenerates the two diagrams for the binary web of 13 and the two-stratum figure from their defining data. The uniform arguments are in the paper.

### Quick checks by topic

| Command, run from this directory | What to look for |
| --- | --- |
| `python3 -B code/binary_pairing.py --through 100 --example 13` | Counts actual orientations of the red graphs for integers 4 through 100. The example for 13 gives word `ADAD` and 56 legs. |
| `python3 -B code/binary_flags.py 2 3 4 6 13 --full` | Constructs both permutations from the signed boundary and web tableau and checks Bruhat order. For 6 the flag size is 25 and the lengths are 24 and 82. For 13 the size is 42 and the lengths are 42 and 172. |
| `python3 -B code/flag_masks.py --prime 2 --trials 1` | The Braden cut in `S_8` has one degree-zero mask and the entire integral local form is `(2)`. |
| `python3 -B code/flag_masks.py --prime 3 --trials 1` | A two-flower word in `S_13` gives `(-3)`. Localization and polynomial divided differences compute the entry independently. |
| `python3 -B code/pruned_flag_masks.py --scalar 4` | A three-flower word in `S_18` has one defect-zero mask and local form `(4)`. The script prints the full reduced word and the skipped increasing positions. |
| `python3 -B code/layered_flags.py --k 5 --values 2 3 --full` | Reconstructs the two padded strata in the same `S_15` Schubert variety. The permutations keep 6 and 2 initial entries, respectively. |
| `python3 -B code/james_partitions.py --full` | Gives both permutations and compressed partitions of 10,688,760 for the 17-flower James example in characteristic 3,299. |
| `python3 -B code/tensor_mass.py '' T TT` | Direct contraction of the first three open all-top webs gives 66, 185 and 532 degree-one coefficients, each equal to one. |
| `python3 -B code/check_charge.py --max-m 7` | Enumerates the selected tableaux. At `m=7`, 9,765 of the 32,768 choices have charge 67. |

A cut and an orientation are part of a flag example. In particular the general aligned-cut program gives a one-flower example in `S_9`. The printed Braden example uses a cut inside a pair and lies in `S_8`. The three-flower `(4)` calculation likewise specifies its own word and cut.

The nil Hecke calculations verify complete matrices for the indicated reduced words. The proof in Section 4 yields a cyclic direct summand in the local Bott–Samelson cokernel for **every** reduced expression. Its consequence for ordinary integral intersection complexes detects torsion primes. The exponent of their stalk or costalk torsion is a separate question.
