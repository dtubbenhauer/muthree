# Proof map

[Complete manuscript](paper.md) · [All six theorem statements and 34 lemmas](theorem-index.md) · [Lean declarations](../code/Lean/FIDELITY.tsv)

## Making integers and detecting primes

1. On a single flower the two directions of the red ring give the scalar $\pm2$. Closing the web against its matching determines the integral mixed Hom ranks. A pigment evaluation proves that the drawn foams generate these groups in the larger families. [One flower](paper.md#thm:flower-pairing) · [Mixed Hom](paper.md#lem:mixed-hom) · [Generators](paper.md#lem:pigments)
2. On the binary web the two local moves double a partial count or increase it by one. The final cap adds two. For $n\ge4$, reading the binary expansion of $n-2$ gives the web in logarithmic size. The transfer counts orientations with the prescribed outdegrees, so [Lemma 3G.2](paper.md#lem:polygon-closure) gives the **full** integral pairing. [Binary construction and proof of Theorem 1B.1](paper.md#proof-thm:integer-pairings) · [Example for 13](paper.md#fig:binary)
3. Cut the web and the matching at the same boundary gap. A pair of tableaux gives the two permutations. The signed web–KLR comparison and modular labels transport the matching multiplicity to the coefficient of the lower ordinary KL basis element. The same pair works for every prime. [Tableau algorithm](paper.md#lem:rectangle-two-rsk) · [Integral comparison](paper.md#lem:integral) · [Proof of Theorem 1C.1](paper.md#proof-thm:flags)
4. For aligned labels, the two functors in the local comparison evaluate on the same multiplicity-one generic summand. The integral scalar ideal therefore gives the Smith valuation. In every reduced expression the middle Bott–Samelson form has a cokernel summand of order $n$. For the **ordinary integral intersection complex** the conclusion is the presence of each prime divisor in a stalk or costalk. [Scalar diagram](paper.md#proof-prop:local-primary-form) · [Every reduced word](paper.md#cor:integral-local-intersection) · [Ordinary IC](paper.md#thm:flags)
5. Apply Williamson’s comparisons with their respective prime bounds to get the modular character counterexamples. Separately, [§4G](paper.md#sub:layered) reverses the order by $d(t)=t^{-1}w_0$. Adding the same prefix to $d(x)$ and $d(w)$ places the strata in a single Schubert variety $Y_k$. [Proof of Theorem 1D.1](paper.md#proof-cor:james) · [Many strata](paper.md#thm:layered)

## Disk, strip and annulus

| Family | What gets counted | How it enters the result |
| --- | --- | --- |
| Honeycomb disk | Independent choices of a flower projector or its complement. With exterior colors fixed, retracted disks each have one six-arc coloring. | Nonzero orthogonal projectors yield many indecomposable summands. Bounding the number of labels and shifts forces a large coefficient at one shift. [Projector calculation](paper.md#proof-lem:packing-projectors) · [Theorem 1E.1](paper.md#proof-thm:honeycomb) · [Matching upper bound](paper.md#cor:optimal-web) |
| Finite strip | A corrected prefix, a two-state middle transfer, and two terminal words. Two steps of the middle transfer multiply by two. | The coefficient of degree one in the corrected dual canonical vector gives the ordinary $\mu$-coefficient. The parity of the strip length selects the terminal word. [Theorem 1E.2](paper.md#proof-thm:strip) · [Prefix calculation](paper.md#app:prefix) · [Varying the lower word](paper.md#prop:strip-sum) |
| Near-Steinberg annulus | Winding gives an affine permutation. Counts of low-charge tableaux and a mean-charge estimate give spherical coefficients. | Averaging converts a spherical coefficient $A$ in degree $j$ to an ordinary coefficient at least $A/N!$ by degree $2j+a$. The special annular column then yields group cohomology in sufficiently large characteristic. [Averaging](paper.md#lem:affine-averaging) · [Theorem 1E.3](paper.md#thm:affine) · [Cohomology transfer](paper.md#proof-cor:affine) |

[Formal proofs, hypotheses, and example checks](verification.md)
