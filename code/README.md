# Computations for Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

The Python programs construct the webs and permutations in the paper, compute the local intersection forms, and regenerate the two Laurent tables used in Appendix C. The verification uses Python 3.10 or newer and its standard library. Run all commands below from the **repository root**, with assertions enabled.

## Reproduce the computations

```sh
python3 -B code/verify.py
```

The suite checks the flower colorings, transfer matrices, permutation labels, finite strips and low-charge tableaux. It also rebuilds both tables coefficient by coefficient and compares three generated TikZ drawings with the manuscript figures. Success ends with `All requested checks passed. Both Laurent tables and the three generated drawings agree.`

To include the SageMath checks, run the command below with `sage` on your path. The additional scripts compute full Kostka–Foulkes polynomials, root multiplicities and Littlewood–Richardson coefficients. They were developed with SageMath 10.4.

```sh
python3 -B code/verify.py --sage
```

## Worked examples

| Paper | Command from the repository root | Expected result |
| --- | --- | --- |
| Binary pairing, §3G | `python3 -B code/binary_pairing.py --through 100 --example 13` | Independent orientation counts for 4 through 100. The web for 13 has word `ADAD` and 56 legs. |
| Three-row flag labels, §4 | `python3 -B code/binary_flags.py 2 3 4 6 13 --full` | Both permutations and their Bruhat comparison. For 6 their lengths are 24 and 82 in `S_25`. For 13 they are 42 and 172 in `S_42`. |
| Braden's pair, §4A | `python3 -B code/flag_masks.py --prime 2 --trials 1` | The cut inside a pair gives the complete local form `(2)` in `S_8`. The aligned cut in the preceding program gives a different pair in `S_9`. |
| Two flowers, §4E | `python3 -B code/flag_masks.py --prime 3 --trials 1` | The complete local form is `(-3)` in `S_13`. Localization and polynomial divided differences give the same entry. |
| Three flowers, §4E | `python3 -B code/pruned_flag_masks.py --scalar 4` | The displayed word in `S_18` has one defect-zero mask. Its local form is `(4)`. |
| Two strata, §4G | `python3 -B code/layered_flags.py --k 5 --values 2 3 --full` | Two lower permutations in the same `S_15` Schubert variety. They share 6 and 2 initial entries with the upper permutation, respectively. |
| James's conjecture, §4H | `python3 -B code/james_partitions.py --full` | Both permutations and compressed partitions of 10,688,760 in characteristic 3,299. |
| The honeycomb, §5A | `python3 -B code/check_local_flower.py` | The fixed exterior coloring has 21 extensions over one flower. |
| The all-top chain, §6D | `python3 -B code/tensor_mass.py '' T TT` | For one, two and three flowers, respectively, 66, 185 and 532 degree-one coefficients are nonzero and each equals one. |
| Low-charge tableaux, §7C | `python3 -B code/check_charge.py --max-m 7` | At `m=7`, 9,765 of the 32,768 selected tableaux have charge 67. |

Each local matrix in §4E is for the specified cut and reduced word. Section 4F proves that the local Bott–Samelson cokernel has a cyclic direct summand of the prescribed order for every reduced expression. For the ordinary integral intersection complex the result detects the primes in stalk or costalk torsion.

## Exact tables

- [binary-double-tables.json](binary-double-tables.json) records the two transfers and two caps for the doubled binary web. The [second graph reducer](binary_matrix_audit.py) checks every Laurent coefficient using a different gluing implementation and a different order of face reductions.
- [single-cell-tables.json](single-cell-tables.json) records the open-cell coloring transfers used to count the degree-one coordinates of an all-top chain.

Section 8 of the [paper](../Hexagonal_webs.pdf) describes the calculations. The [Lean project](Lean/) contains the formal proofs and their mathematical inputs.
