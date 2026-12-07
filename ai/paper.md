# Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients

Tom Goertzen, Abel Lacabanne, Daniel Tubbenhauer and Pedro Vaz

[PDF](../Hexagonal_webs.pdf) · [LaTeX](../main.tex) · [Theorems and lemmas](theorem-index.md) · [Drawings](diagrams.md) · [Read by section](sections/README.md)

## Abstract

In sl3 webs, hexagonal flowers exhibit Williamson's torsion explosion, give sharp bounds for dual canonical coefficients, and give large Kazhdan–Lusztig mu-coefficients. Annular hexagonal webs give exponential lower bounds for finite group cohomology in varying degree.

<a name="sec:introduction"></a> <a name="section-1"></a>

## 1. Introduction

We use webs to study Schubert torsion and Kazhdan–Lusztig (KL) coefficients, continuing ([G+26c](#ref-G26b), [G+26a](#ref-G26a)).[^1] The picture to keep in mind is the *(daffodil) flower* in [Figure 1](#fig:flower) and [Figure 2](#fig:opening-shape).

<a name="fig:flower"></a>

**Figure 1.** The flower $W$, its matching $R$, and the two orientations of the red ring. The reduction foam is $p\colon W\to R$ and its reflection is $i\colon R\to W$. Filled vertices of the blue web are sources and open vertices are sinks. (We use some colors and recommend reading the paper in color.) [Drawing](../Hexagonal_webs.pdf#page=1)

One can think of the webs and foams here as a topological counterpart to Khovanov–Lauda–Rouquier (KLR) algebras and Soergel bimodules, via a version of categorical Howe duality. How do webs do the work? If a planar graph is trivalent except for boundary leaves and each bounded face has at least six sides, Euler’s formula bounds the number of nonhexagonal bounded faces linearly in the number of leaves. So when there are many more faces than leaves, nearly all the bounded faces are hexagons. If we are looking for “weird” behavior, flowers are a natural place to start. Their different arrangements give a common geometric approach to Schubert torsion, large coefficients and group cohomology. The surprise is how much we can construct and explain simply by arranging hexagons in different ways.

<a name="section-1A"></a>

### 1A. One flower

Webs, a certain way to write a linear map, have been around for donkey’s years and come in many disguises. They represent molecular valence bonds, tensors diagrams, and angular-momentum couplings. They appear in the counting of edge colorings, in lattice models in statistical mechanics, and in particle-physics birdtracks. They give skein formulas for link polynomials, encode lattice paths and Young tableaux, give bases of Specht modules, and appear in subfactor planar algebras. They also give matrix permanents and immanants, describe configurations of orthogonal lines, and label components of Satake fibers. Their duals give nonpositively curved triangulations. They represent cluster variables and functions on character varieties, describe convolution in equivariant $K$-theory, and record how three superimposed dimer coverings connect boundary vertices. And we probably forgot many other appearances.

Of particular importance here are $\mathfrak{sl}_3$ webs (webs for short) as in ([Kup96](#ref-Kup96)). The flower $W$ in [Figure 1](#fig:flower) and [Figure 2](#fig:opening-shape) is a hexagon surrounded by six hexagons. A cut at the boundary gives a permutation whose Robinson–Schensted–Knuth (RSK) shape has at most three rows, as in [Figure 2](#fig:opening-shape). Join the centers of neighboring petals to draw the red ring as in [Figure 1](#fig:flower). Erase the petal boundaries and pair the exposed ends. This gives the six arcs of $R$ in [Figure 1](#fig:flower). What does this operation remember?

<a name="fig:opening-shape"></a>

**Figure 2.** A daffodil and the $\mathfrak{sl}_3$ flower web. The red dash marks the $S_9$ cut. Its RSK shape is $(5,3,1)$. [Drawing](../Hexagonal_webs.pdf#page=2)

An $\mathfrak{sl}_3$ foam ([Kho04](#ref-Kho04)) (foam for short) is a cobordism between webs, and stacking foams composes them. The reduction gives a foam $p:W\to R$. Turn it upside down and reverse the facet orientations to get $i:R\to W$ with the same boundary arrows. Apply $i$ first and then $p$ to get $pi$. Their composite counts orientations of the red ring. There are two, clockwise and counterclockwise, so $pi=\pm2\,\operatorname{id}_R$. Here $\operatorname{id}_R$ is the identity foam of $R$. By [Section 2D](#sub:integral-pairing), $i$ and $p$ generate the two integral degree-zero Hom groups. Thus $R$ splits off $W$ over $\mathbb Q$ and ceases to split off in characteristic two. Khovanov and Kuperberg used this flower for their first counterexample to dual canonicity of their non-elliptic web basis ([KK99](#ref-KK99), §8). Morrison and Nieh draw the foam $i$ in ([MN08](#ref-MN08), Figure 2), and Robert describes the red-ring-count ([Rob15](#ref-Rob15)). Which integers can take the place of two?

<a name="section-1B"></a>

### 1B. Making integers

Place two flowers side by side so that they share two petals, one above the other. The red rings therefore share the edge joining the centers of these petals. On the exposed side of the upper petal insert two vertices and attach a leg to each. The petal now has eight sides. Repeat the same join on the right to make a chain of flowers. See [Figure 3](#fig:first-counts).

<a name="fig:first-counts"></a>

**Figure 3.** The first three chains. Above, the red rings run through the petals of the blue web. The yellow face at each join is the octagon. Below, a filled red vertex needs two outgoing arrows, corresponding to an octagon, and an open one needs one. [Drawing](../Hexagonal_webs.pdf#page=3)

As for one flower, the absolute value of the foam pairing counts orientations of the red graph. Each hexagonal petal needs one outgoing arrow, and each octagonal petal needs two. Along a path of vertices with just two edges, one arrow forces the next. We draw each such path as a single edge in the last two graphs of [Figure 3](#fig:first-counts).

For two flowers there are three routes between the shared petals. Choose which route points up to the octagon. The other two must point down, so the count is three. For three flowers, first orient the top horizontal edge. At its head both remaining edges must point down. At its tail we may choose which of the two remaining edges points down. The bottom horizontal edge is then forced. This gives two choices in each direction, hence four orientations. In general, a chain of $n-1$ flowers with all octagons on top gives $n$, answering Robert’s question ([Rob15](#ref-Rob15), p. 1327) up to sign (our scalar is always up to sign and we stop saying that).

Can we make a large integer with a small web? In [Section 3G](#sub:binary) we build a red graph one binary digit at a time. One local move doubles the running count and another adds one. To make $13$, for example, write $13-2=1011_2$ in binary. The first two digits give $2$. For each remaining $1$, we double and add one, going from $2$ to $5$ to $11$. Closing the graph adds the final two.

The same idea works for every $n\ge2$. The pairing is full when the two foams generate their respective integral degree-zero Hom groups. See [Section 2B](#sub:webs-and-foams) for non-ellipticity and [Definition 2C.2](#def:red-fitting) for minimality.

<a name="thm:integer-pairings"></a>

**Theorem 1B.1.** For every $n\ge2$, there is a connected non-elliptic $\mathfrak{sl}_3$ web and a matching whose full integral degree-zero foam pairing is $\pm n$. The web has $O(\log n)$ faces and legs, and its red graph is minimal and connected.

What does this have to do with the results in the abstract? The primes dividing the pairing give torsion on a Schubert variety. For the other results we arrange the hexagons differently. With details to follow below, disks and strips give coefficients of canonical bases, and annuli give bounds for group cohomology.

<a name="section-1C"></a>

### 1C. From the web to a Schubert variety

For the web in [Theorem 1B.1](#thm:integer-pairings), every integral degree-zero composite from the matching through the web and back is a multiple of $n$. Thus the matching splits off in characteristic $p$ precisely when $p\nmid n$.

Write $S_D$ for the symmetric group on $D$ letters. Choose a gap between consecutive legs and open the boundary out into a line, reading clockwise from the gap. Use the same cut for the web and its matching. The matching gives a permutation $x$ and the web gives a permutation $w$. (In [Figure 1](#fig:flower), $W$ gives $w$ and $R$ gives $x$. Moreover, cutting the single flower between the two legs of one pair recovers Braden’s example in $S_8$ ([WB12](#ref-WB12), Appendix A, Theorem A.14).) A leg is positive if its arrow points out of the web and negative if it points in. The cut determines the signed boundary word and hence the dimension $D$ of the common flag space in [Section 4B](#sub:two-flags). (Both the labels and $D$ can depend on the cut, but this can mostly be ignored, see [Lemma 4D.2](#cor:chain-flag-coefficient).) Write $\underline H_x$ for the ordinary KL basis element indexed by $x$ ([KL79](#ref-KL79)), and ${}^p\underline H_w$ for the $p$-canonical basis element indexed by $w$. The notation $[\underline H_x]$ extracts the coefficient of $\underline H_x$ in the ordinary basis. The order $x<w$ is the Bruhat order and $X_w$ is the Schubert variety indexed by $w$ in the full flag variety of a $D$-dimensional space. The indicator $\mathbf{1}_E$ is one if $E$ holds and zero otherwise.

<a name="thm:flags"></a>

**Theorem 1C.1.** For every $n\ge2$, there are $4321$-avoiding permutations $x<w$ in $S_D$, with $D=O(\log n)$, such that

$$
[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p\mid n}
 \qquad\text{for every prime }p.
$$

For each prime $p\mid n$, the integral intersection complex of $X_w$ has $p$-torsion in a stalk or costalk.

<a name="statement-1C.2"></a>

**Remark 1C.2.** Could overlapping reductions give torsion at primes $p$ in flag size $O(\sqrt{\log p})$? This seems likely, see [Section 4I](#sec:better), and is optimal in some sense, see [Lemma 4I.1](#L:Optimal).

If the lower label has at most two rows in RSK shape, every off-diagonal coefficient at that label vanishes (see [Remark 4D.3](#rem:three-row-threshold)). With three rows we can prescribe any nonempty finite set of primes at one pair by taking $n$ to be their product.

<a name="statement-1C.3"></a>

**Example 1C.3.** [Theorem 1C.1](#thm:flags) implies that Williamson’s torsion explosion ([Wil17](#ref-Wil17)) is already visible in chains of these flowers; in particular, for three row partitions. Here is how.

Can three flowers give five? Move the second octagon from the top to the bottom.

[Three-flower chains with the second octagon at the top or at the bottom.](../figures/three-flowers-comparison.tex)

Alternating top and bottom marks in a chain of $k$ flowers gives the absolute pairing $\lambda=F_{k+2}$, with Fibonacci numbers normalized by $F_1=F_2=1$. The five-flower-chain is drawn in [Figure 16](#fig:chain). Here are the first five examples. For each chain we choose a cut between two matched pairs (an aligned cut). The last two columns give the RSK shapes of the matching permutation $x$ and the web permutation $w$ in $S_D$. The first row uses the red cut in [Figure 2](#fig:opening-shape).

$$
\begin{array}{c|c|c|c|c}
\text{flowers} & \text{absolute pairing }\lambda & D
  & \operatorname{sh}(x) & \operatorname{sh}(w) \\
\hline
1 &  2 &  9 & (3,3,3) & (5,3,1)  \\
2 &  3 & 13 & (5,4,4) & (7,5,1)  \\
3 &  5 & 18 & (6,6,6) & (10,6,2) \\
4 &  8 & 22 & (8,7,7) & (12,8,2) \\
5 & 13 & 27 & (9,9,9) & (15,9,3)
\end{array}
$$

For $45$ flowers the scalar is the prime $F_{47}=2\,971\,215\,073$. Williamson obtains the same prime in $S_{143}$, where the lower permutation has $92$ rows in RSK shape ([Wil17](#ref-Wil17), Theorem 1.1 and §6.2). Our pair lies in $S_{207}$, and both shapes still have at most three rows.

In fact, we can say a little more. (On a first reading, feel free to skip to the next subsection.)

<a name="ex:intro-six"></a>

**Example 1C.4.** Insert one hexagon on the top rail of the three-flower chain with both joins marked below. The two partial orientation counts $(2,1)$ become $(4,1)$, and the right end gives $4+2=6$ as in [Section 3G](#sub:binary). The resulting web has $34$ legs. At the cut in [Figure 4](#fig:intro-six), $x$ reverses the eight consecutive triples and fixes $25$. In one-line notation,

$$
w=(9,15,2,17,3,5,6,11,1,18,4,12,13,20,7,21,8,14,23,24,10,25,16,19,22).
$$

The coefficient $[\underline H_x]\,{}^p\underline H_w$ is one for $p=2,3$ and zero otherwise.

<a name="fig:intro-six"></a>

**Figure 4.** The red graph with the extra hexagon $A$, its $34$-leg web with the cut marked, and the two permutations in $S_{25}$. A dot in column $i$ gives the permutation value, counted from below. The darker grid lines mark blocks of five. [Drawing](../Hexagonal_webs.pdf#page=4)

For the aligned binary labels in [Theorem 1C.1](#thm:flags), the middle local intersection form at $x$ has a $\mathbb Z/n\mathbb Z$ summand in its cokernel for every reduced word for $w$ (see [Lemma 4F.2](#cor:integral-local-intersection)). [Figure 27](#fig:layered) shows a single example where one part detects $2$ and another detects $3$.

<a name="section-1D"></a>

### 1D. Counterexamples to the bounds of Lusztig and James

[Theorem 1C.1](#thm:flags) almost directly (with modern technology) implies the following. Here we use the restricted-weight formulation of Lusztig’s character formula, with the expected bound $p>D$ for $\operatorname{SL}_D$. Lusztig’s original formulation ([Lus80](#ref-Lus80)) used the Jantzen region ([Wil17](#ref-Wil17), Introduction, footnote 1, and Proposition 7.2). James’s conjecture ([Jam90](#ref-Jam90)) predicts that the characteristic $p$ decomposition numbers of the symmetric group agree with those of the complex Hecke algebra at a primitive $p$th root of unity when $p$ exceeds the block weight.

<a name="cor:james"></a>

**Theorem 1D.1.** Let $p\mid n$ and let $D$ be the flag size in [Theorem 1C.1](#thm:flags).

1.  If $p>D$, Lusztig’s character formula fails for some regular $p$-restricted highest weight of $\operatorname{SL}_D$ in characteristic $p$.

2.  If $p>D(D-1)/2$, James’s conjecture fails for $S_{pD(D-1)/2}$ in characteristic $p$.

For $n=p$ both conclusions hold for every prime $p\ge2^{14}$.

For every sufficiently large prime, the same three-row-construction gives both counterexamples.

<a name="statement-1D.2"></a>

**Remark 1D.2.** Mathas and Speyer found many explicit counterexamples to James’s conjecture long before the present work ([Mat26](#ref-Mat26), [Matxx](#ref-Matxx), [Spe26](#ref-Spe26)). Mathas has also communicated over $2000$ explicit James counterexamples and a smaller list of Lusztig counterexamples. Mathas’ conjectural family would give James counterexamples for every prime $p>5$, with block weight $(p+5)/2$. Their approach uses explicit Gram matrix calculations for Specht modules, whereas ours uses webs to construct counterexamples geometrically. We believe that both perspectives are worthwhile.

<a name="statement-1D.3"></a>

**Remark 1D.3.** Taking $n=p$ gives a counterexample to Lusztig’s bound for $\operatorname{SL}_D$ with $D=O(\log p)$ and a counterexample to James’s conjecture for $S_k$ with $k=O(p(\log p)^2)$. The geometry in [Section 4I](#sec:better) suggests that an extension of the construction could give $D=O(\sqrt{\log p})$ and $k=O(p\log p)$ along an unbounded sequence of primes.

<a name="ex:glimpse-james"></a>

**Example 1D.4.** At each join, `T` means we turn the upper shared hexagon into an octagon, and `B` means we turn the lower one into an octagon. Reading the joins from left to right in [Figure 5](#fig:glimpse-flags) gives `TBTBTBTTBTTBTBTB`.

The first `T` gives the partial orientation counts $(1,2)$ in [(3B.1)](#eq:transfer). At each interior `T`, add the first entry to the second. At each interior `B`, add the second entry to the first. This gives $(773,1263)$ just before the final `B`, which closes the graph with $773+2\cdot1263=3299$ orientations, a prime number. The $54$ boundary pairs give flag size $D=81$. At the first cut between pairs, $x$ reverses $27$ triples and $w$ has shape $(45,26,10)$.

Thus Lusztig’s conjectured bound fails for $\operatorname{SL}_{81}$ in characteristic $3299$. The same chain gives a James counterexample for the symmetric group on $3299\binom{81}{2}=10\,688\,760$ letters. Its partitions are $(3298\rho+t w_0\rho)'$ for $t=x,w$, where $\rho=(80,\ldots,0)$, $w_0$ reverses the entries and prime denotes conjugation. Both have empty $3299$-core and block weight $3240<3299$ (cf. [Section 4H](#sub:lusztig-james)).

<a name="fig:glimpse-flags"></a>

**Figure 5.** The red graph of seventeen flowers, with bivalent paths contracted. Each letter marks the top or bottom of its rung. Filled vertices need two outgoing arrows and open vertices need one. The dashed cuts give the two partial orientation counts. [Drawing](../Hexagonal_webs.pdf#page=5)

<a name="section-1E"></a>

### 1E. Three other arrangements of hexagons

Write $P_{x,y}(q)$ for the ordinary KL polynomial and $\ell$ for Coxeter length. For $x<y$ of odd length gap $d=\ell(y)-\ell(x)$, set $\mu(x,y)=[q^{(d-1)/2}]P_{x,y}(q)$. In all other cases set $\mu(x,y)=0$.

Our earlier papers found large $\mu$-coefficients in planar and annular webs ([G+26c](#ref-G26b), [G+26a](#ref-G26a)). Here we use the three webs in [Figure 6](#fig:intro-families). The disk is treated in [Section 5](#sec:honeycomb), the strip in [Section 6](#sec:finite) and the annulus in [Section 7](#sec:annular). The below is compressed; details are given in the corresponding sections.

<a name="fig:intro-families"></a>

**Figure 6.** Seven flowers (disk), two flower centers joined by a connector (strip), and a flower on an annulus cut open along the dashed seam (annulus). These are the first interesting configurations in an infinite family of their kind. [Drawing](../Hexagonal_webs.pdf#page=6)

*A disk.* Let $H_L$ be the radius-$L$ honeycomb disk. Each dot is a hexagon, e.g. the disk $H_6$ has $127$ faces and $42$ legs. On each marked flower choose the projector onto the matching or its complement. The seven independent binary choices give $2^7=128$ nonzero orthogonal projectors in characteristic zero. $H_L$ is itself a non-elliptic basis web and fits $\Theta(L^2)$ disjoint flowers. These independent choices of projectors are a categorical counterpart to the many flow loops in the flat webs of Khovanov and Kuperberg ([KK99](#ref-KK99), §8). The number of summands outgrows the number of labels and shifts. Use $v$ for the web bracket and tensor grading variable. Write $[b]_{\mathrm{dc}}H_L$ for the Laurent-polynomial-coordinate of the dual canonical vector $b$ and $[v^t]$ for extraction of the coefficient of $v^t$.

<a name="thm:honeycomb"></a>

**Theorem 1E.1.** In characteristic zero, $H_L$ has $2^{\Omega(L^2)}$ nonzero orthogonal degree-zero idempotents. For some $b_L$ and $t_L$,

$$
[v^{t_L}]\,[b_L]_{\mathrm{dc}}H_L\ \ge\ 2^{\Omega(L^2)} .
$$

(Both conclusions hold for the all-positive-boundary as well.)

This gives the sharp order $2^{\Theta(k^2)}$ for the largest single coefficient among non-elliptic webs with at most $k$ legs (see [Lemma 5B.1](#cor:optimal-web)).

*A strip.* The middle web has $27$ positive legs and leading tensor word $c$. We compute the coordinates at $a$ and $a'$ of the dual canonical vector with leading word $c$, where

$$
c=\mathtt{AABABBAACACC}\,\underbrace{\mathtt{BBBAACACC}}_{\text{repeat}}\,\mathtt{BBCBCC},
 \qquad a=(\mathrm{ABC})^9,\qquad a'=(\mathrm{ABC})^7\mathrm{AABBCC}.
$$

For a word $u$, let $\pi(u)$ list the positions of $\mathrm{C}$, then $\mathrm{B}$, then $\mathrm{A}$, increasingly within each block. The two ordinary $\mu$-coefficients in $S_{27}$ are

$$
\mu\big(\pi(a),\pi(c)\big)=2,\qquad \mu\big(\pi(a'),\pi(c)\big)=0 .
$$

For the first pair the length gap is $41$, so the $2$ occurs at $q^{20}$. Let $c_k$ be the word above with $k$ copies of the middle block, and set $y_k=\pi(c_k)$. Put $a_k=(\mathrm{ABC})^{6+3k}$ and replace its last $\mathrm{ABCABC}$ by $\mathrm{AABBCC}$ to get $a'_k$.

<a name="thm:strip"></a>

**Theorem 1E.2.** For $k\ge0$ the two ordinary $\mu$-coefficients are

$$
\Big(\mu\big(\pi(a_k),y_k\big),\,\mu\big(\pi(a'_k),y_k\big)\Big)
 =
 \begin{cases}
 (0,2^{k/2}) & k\text{ even},\\
 (2^{(k+1)/2},0) & k\text{ odd}.
 \end{cases}
$$

The finite companion gives this seed and its correction for $k=1$ ([G+26c](#ref-G26b), §9B). The correction here works for every $k$. In particular, $k=2r-1$ gives $\mu=2^r$ in $S_{18r+9}$ for $r\ge1$. Varying the lower tensor words gives a family with sum $4^k$ (see [Lemma 6C.1](#prop:strip-sum)).

For the all-top chains in [Figure 3](#fig:first-counts), fork each negative leg into two positive legs and correct the web. If $y$ is the permutation read from the corrected web on $3k$ positive legs, then $\mu(x,y)\in\{0,1\}$ for every minimum-length representative $x$ of the coset $x(S_k\times S_k\times S_k)$ in $S_{3k}$. The first three chains have $66,185,532$ nonzero coefficients (cf. [Lemma 6D.1](#prop:square-mass)).

*Flowers on an annulus.* We leave $\mathfrak{sl}_3$ for this example. The $21$-hexagon web gives the affine permutation $C_4$ with window $[36,29,21,13,5,-3,-11,-19,-26]$, its values on $1,\ldots,9$ ([G+26a](#ref-G26a)). For $w_0=[9,8,\ldots,1]$ the top coefficient is $[q^{41}]P_{w_0,C_4}(q)=36\,672$ ([SS16](#ref-SS16), §2), ([Lüb20](#ref-Lue20), Theorem 4.7). Thus $\dim H^1(\operatorname{PSL}_9(\mathbb F_p),V)=36\,672$ for large $p$, where $V$ is the simple module of highest weight $(6,p-2,p-2,p-2,p-2,p-2,p-2,6)$ in fundamental weight coordinates (cf. [Section 7](#sec:annular)).

For $m\ge2$ put $N=2m+1$. The near-Steinberg web (the flower on an annulus) has $\Theta(m^2)$ hexagons and affine permutation $C_m$. It lies in the double coset ${}W_f t_\lambda{}W_f$, where ${}W_f=S_N$ and $\lambda=(m,m-1,\ldots,-m)-(e_1-e_N)$. Here the $e_i$ are coordinate vectors and $t_\lambda$ is translation by $\lambda$. Let $w_0$ be the longest element of ${}W_f$. For each $C$ in this double coset that is longest in $C{}W_f$, set

$$
h_C(v)=v^{\ell(C)-\ell(w_0)}P_{w_0,C}(v^{-2}),\qquad
 a=\binom N2,\qquad d_*=m(m-1)+(m-2)^2.
$$

The coefficient of $v$ is the $\mu$-coefficient.

<a name="thm:affine"></a>

**Theorem 1E.3.** For each such $C$, the following are lower bounds at degree cutoff $D$ for $\max_{1\le d\le D}[v^d]h_C(v)$.

$$
\begin{array}{ll}
 D & \text{lower bound} \\ \hline 
 2d_*+a & 2^{m^2/2-O(m\log m)} \\[5pt]
 K_\delta m^2 & 2^{(1-\delta)m^2} \\[2pt]
 2a\sqrt{N+1}+a & 2^{\binom N2-O(N\log N)}
\end{array}
$$

The middle estimate holds for every $\delta>0$, with $K_\delta$ independent of $m,C$, for all sufficiently large $m$.

For $C=C_m$, fix $0<\delta<1$. For all sufficiently large $m$ there is a degree $1\le d\le K_\delta m^2$ such that, for all sufficiently large primes $p$, a faithful absolutely irreducible module $V$ for $G=\operatorname{PSL}_N(\mathbb F_p)$ satisfies

$$
\dim H^d(G,V)\ge 2^{(1-\delta)m^2}.
$$

The same degree $d=O(m^2)$ works for every sufficiently large prime $p$, by [Lemma 7A.1](#cor:affine). Does the bound already hold in degree one? This remains open for these webs.

<a name="statement-1E.4"></a>

**Remark 1E.4.** For another family the annular companion gives $\dim H^1\ge\lceil(m+1)/2\rceil$ ([G+26a](#ref-G26a)), disproving Guralnick’s conjecture ([Gur86](#ref-Gur86)). In concurrent work, Bowman, de la Fuente, Libedinsky and Plaza prove unboundedness in every fixed positive degree ([B+26](#ref-B26)) (with a linear bound).

<a name="section-1F"></a>

### 1F. What is going on?

For readers familiar with KLR algebras or Soergel bimodules, what we do below is a way to compute local intersection forms using foams. The connection takes a little work to spell out, but is well-known (albeit hard to find in the literature). For the KLR side, see e.g. ([Tub14](#ref-TubbenhauerCrystal), [Tub20](#ref-TubbenhauerGln)), and for the Soergel side, see e.g. ([HW18](#ref-HW18), [MV10](#ref-MV10)).

The objects in the introduction look quite different, but the game is the same throughout.

1.  *A flower chain.* Count orientations and we get the foam pairing. Its prime divisors give Schubert torsion and, when large enough, counterexamples to the bounds of Lusztig and James (see e.g. ([Wil17](#ref-Wil17), Proposition 7.2 and §8) for the Soergel side).

2.  *A honeycomb.* Count shifted indecomposable summands and we get the coefficients of the web in the dual canonical basis (see e.g. ([M+14](#ref-MPT14), Theorem 5.31) for the KLR side).

3.  *A strip.* Read the degree-one terms of the corrected web and we get ordinary $\mu$-coefficients (see e.g. ([F+98](#ref-FKK98), [G+26c](#ref-G26b)) for the Soergel side).

4.  *An annulus.* Read the web and we get an affine permutation (see e.g. ([G+26a](#ref-G26a)) for the affine Soergel side). In our examples and in sufficiently large characteristic, its KL coefficients give dimensions of algebraic group cohomology (see e.g. ([Lüb20](#ref-Lue20), Theorem 4.5)). Passing to the finite group preserves these dimensions (see e.g. ([B+01](#ref-BNP01), Theorem 7.5)).

Once the connections are in place, it all comes down to what we can count from a graph. We find arrangements of hexagons that make the counts tractable, and then we do them. Here we get lucky. Calculations with foams, KLR algebras and Soergel bimodules are generally comparable in complexity, with the choice of problem determining which approach has a slight edge. However, for $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$, the foam calculus is particularly simple. The much-loved $\mathfrak{sl}_2$ cobordism calculus as e.g. in ([BN05](#ref-BN05), [Kho00](#ref-Kho00), [Str05](#ref-Str05)) gives us crossingless matchings, which are too simple for this part of the story. One step up, the trivalent $\mathfrak{sl}_3$ webs give us the hexagonal flowers we need.

<a name="section-1G"></a>

### 1G. Lean verification

The Lean verification and all code associated with this project are available in ([G+26b](#ref-Gcode)).

<a name="rem:verification"></a>

**Remark 1G.1.** The Lean formalization covers the six theorems and 33 of the 34 lemmas in this version. The additional lemma is the square-root estimate in [Lemma 4I.1](#L:Optimal). For every $n\ge2$ the formalization computes the full integral foam pairing $\pm n$ and constructs a single pair of permutations $x<w$ for which the $p$-canonical coefficient is $\mathbf{1}_{p\mid n}$ for every prime $p$. It proves the honeycomb multiplicity bound, computes the two ordinary $\mu$-coefficients for every strip length, and derives the three affine coefficient bounds with their degree cutoffs. In the finite group application the degrees are chosen before $p$, and for each sufficiently large $p$ one module realizes all three bounds.

The cited results on webs and foams, parity sheaves, affine Hecke algebras and modular representation theory enter as explicit hypotheses, together with their identifications on the objects used here. The declaration index is `code/Lean/FIDELITY.tsv` (Lean 4.22.0-rc2, mathlib revision `49af9b7fd7e1`). The scripts for the worked examples are described in [Section 8](#sec:methods).

<a name="section-acknowledgments"></a>

### Acknowledgments

We would like to thank Andrew Mathas and Liron Speyer for freely sharing their insights into Lusztig’s and James’s conjectures over the years.

TG acknowledges support from the Australian Research Council through Discovery Project DP230102982. DT acknowledges support from Australian Research Council Future Fellowship FT230100489. PV acknowledges support from the Fonds de la Recherche Scientifique-FNRS (Belgium) under Grant no. J.0235.26. DT thanks the first flower for the example and the next forty-four for making a point.

<a name="sec:flower"></a> <a name="section-2"></a>

## 2. The flower

For the $\mathfrak{sl}_3$ webs, foams and the red graphs used here, see ([Kup96](#ref-Kup96), [Kho04](#ref-Kho04), [Rob15](#ref-Rob15)).

<a name="section-2A"></a>

### 2A. Two ways around a flower

For the flower $W$ and the matching $R$ of [Figure 1](#fig:flower), write $\operatorname{Hom}^0$ and $\operatorname{End}^0$ for the degree-zero maps. Consider

$$
\operatorname{Hom}^0(R,W)\times\operatorname{Hom}^0(W,R)\longrightarrow\operatorname{End}^0(R),
 \qquad (i,p)\longmapsto pi .
$$

The target is $\mathbb Z\,\operatorname{id}_R$. The foams compose to $\pm2\,\operatorname{id}_R$. We show that each foam generates its integral Hom group in degree zero.

<a name="thm:flower-pairing"></a>

**Lemma 2A.1.** The integral degree-zero composition pairing for $W$ and $R$ has matrix $(\pm2)$ and cokernel $\mathbb Z/2\mathbb Z$. Over a field of characteristic two, $R$ does not split off $W$. In every other characteristic it occurs once, unshifted.

We will prove this in [Section 2D](#sub:integral-pairing).

<a name="sub:webs-and-foams"></a> <a name="section-2B"></a>

### 2B. Webs and foams

At a vertex of a $\mathfrak{sl}_3$ web, all three arrows point in or all three point out. A boundary leg pointing out of the web is positive, and one pointing in is negative. A web is non-elliptic when none of the three rules in [Figure 7](#fig:background-web) applies, that is, when there is no circle component, internal digon or internal square.

<a name="fig:background-web"></a>

**Figure 7.** The three Kuperberg bracket relations inside a disk. Filled vertices are sources and open vertices are sinks. Here $[2]=v+v^{-1}$ and $[3]=v^2+1+v^{-2}$. [Drawing](../Hexagonal_webs.pdf#page=8)

A foam $F:W\to V$ has $W$ at the bottom and $V$ at the top. In [Figure 8](#fig:background-foam) each edge sweeps out a facet, and the vertex sweeps out the seam where all three meet. A dot on a facet has degree two. Stacking $G$ on top of $F$ gives $GF$. To reflect a foam, turn it upside down and reverse the facet orientations, keeping the boundary arrows fixed. We use the integral graded foam category of ([Kho04](#ref-Kho04)), allow grading shifts and split idempotents. Over a ring $A$ we tensor the Hom groups with $A$.

<a name="fig:background-foam"></a>

**Figure 8.** In the identity foam $Y\times[0,1]$, the vertex of the tripod $Y$ traces the red seam. On the right, glue the cap to the dotted cup along the dashed circle. The resulting one-dot sphere evaluates to zero. [Drawing](../Hexagonal_webs.pdf#page=9)

An example of a foam is the (un)zip given as a movie in [Figure 9](#fig:background-zip).

<a name="fig:background-zip"></a>

**Figure 9.** Three slices of a zip. The seam reaches its lowest point at $t=0$. Above it, each slice meets the seam twice, once at the source and once at the sink. Read backwards for an unzip. [Drawing](../Hexagonal_webs.pdf#page=9)

To compute $\operatorname{Hom}(W,V)$, reflect $W$, reverse its arrows and glue it to $V$ along their common $b$ boundary legs. Write $\overline W V$ for this closed web and $\langle \overline W V\rangle$ for its bracket, the Laurent polynomial evaluated using the relations in [Figure 7](#fig:background-web), with empty diagram $1$.

For a single arc $I$ the closure is a circle and $b=2$. Strips with zero, one or two dots form a basis of $\operatorname{End}(I)$. Its graded rank is

$$
\text{zero, one or two dots: }
 \qquad 1+v^2+v^4=v^2[3].
$$

On four legs we can close the same matching in two ways, as in [Figure 10](#fig:matching-closures).

<a name="fig:matching-closures"></a>

**Figure 10.** Glue the reflected $A$ below the dashed line. Closing it with $A$ gives two circles, with $B$ one. The graded ranks of $\operatorname{End}(A)$ and $\operatorname{Hom}(A,B)$ are $v^4[3]^2$ and $v^4[3]$, respectively. [Drawing](../Hexagonal_webs.pdf#page=9)

<a name="lem:mixed-hom"></a>

**Lemma 2B.1.** Let $W$ and $V$ share a signed boundary with $b$ legs. The integral group $\operatorname{Hom}(W,V)$ is graded free of rank polynomial $v^b\langle \overline W V\rangle$. If the bracket is monic of degree $b$, $\operatorname{Hom}(W,V)$ and $\operatorname{Hom}(V,W)$ have rank one in degree zero and vanish below it.

<a name="proof-lem:mixed-hom"></a>

*Proof.*

Bending the boundary identifies $\operatorname{Hom}(W,V)$ with the state group of $\overline W V$ shifted up by $b$ ([M+14](#ref-MPT14), Definition 3.1 and Lemma 3.7). The same bending works over $\mathbb Z$, where the state group is free of graded rank $\langle \overline W V\rangle$ ([Kho04](#ref-Kho04), Corollary 2). The bracket is unchanged on exchanging $W$ and $V$ and is symmetric under $v\mapsto v^{-1}$. If its highest term is $v^b$, its lowest is $v^{-b}$. After the shift, both graded ranks therefore start with $1$ in degree zero.

<a name="sub:red-graph"></a> <a name="section-2C"></a>

### 2C. Building a red graph

Which faces can we shade? The six petals in [Figure 1](#fig:flower) obey a rule at each vertex, specified in [Figure 11](#fig:red-selection).

<a name="fig:red-selection"></a>

**Figure 11.** One selected face leaves a gray end. Two force a red edge. With three, the crossed edges of the web would meet at the vertex. [Drawing](../Hexagonal_webs.pdf#page=10)

The following is ([Rob15](#ref-Rob15), Definition 3.1).

<a name="def:red-graph"></a>

**Definition 2C.1.** Choose a nonempty set of bounded disk faces of $W$, leaving at least one sector unshaded at every vertex. Put a red vertex in each chosen face and a red edge across every side shared by two chosen faces. This is the red graph $G$.

At a selected $2k$-gon $f$, let $d$ be its degree in $G$. The $d$ crossed sides have disjoint endpoints. At each of the remaining $2k-2d$ vertices, the half-edge sticking out of $f$ lies on no selected face boundary. These are the gray half-edges at $f$. Their number is its external degree. Pair them at each face, one pointing in and one pointing out, to obtain a paired red graph. In our constructions each selected face has zero or two gray ends, so the pairing is forced. See [Figure 12](#fig:background-reduction).

<a name="fig:background-reduction"></a>

**Figure 12.** The foam $p$ for the flower. Unzip the six web edges crossed by the red cycle. Each shaded face becomes a digon. At $f$, removing the digon joins $a$ to $b$. [Drawing](../Hexagonal_webs.pdf#page=10)

For the reduced web $R$, erase the boundaries of the selected faces and join the gray pairs. For the foam $p:W\to R$, unzip the crossed web edges as in [Figure 9](#fig:background-zip), read backwards. These unzips are disjoint. A face with two gray ends gives a digon to remove, and a face with none gives a circle to cap. In Robert’s general construction four gray ends give a square, resolved according to the pairing. Reflect the foam to get $i:R\to W$, cf. ([Rob15](#ref-Rob15), Definitions 3.12–3.13). The following is ([Rob15](#ref-Rob15), Definitions 3.3 and 4.9).

<a name="def:red-fitting"></a>

**Definition 2C.2.** Give the red edges arrows. The level of a selected $2k$-gon $f$ is $\ell(f)=2-k+\operatorname{outdeg}(f)$. The total level is the sum over the selected faces. An orientation is fitting if all levels are nonnegative. A graph admitting one is admissible. An admissible graph is exact if its total level is zero, and minimal if no proper nonempty subset of its vertices induces an admissible graph.

Each red edge contributes once to the total outdegree. Hence the total level is independent of the arrows. In an exact graph every fitting orientation has level zero at every face. A hexagon needs one outgoing arrow, an octagon two. See [Figure 13](#fig:red-fit).

<a name="fig:red-fit"></a>

**Figure 13.** Every petal on the left sends out one arrow. Reversing the top edge gives levels $+1$ and $-1$. Only the two cyclic orientations fit. The cycle is minimal. Any proper nonempty subset induces a forest, with too few edges to supply one outgoing arrow per hexagon. [Drawing](../Hexagonal_webs.pdf#page=10)

<a name="prop:red-count"></a>

**Lemma 2C.3.** For an exact paired red graph in a non-elliptic web, $i$ and $p$ have degree zero and

<a name="eq:robert"></a>

**Equation 2C.4.**

$$
pi=\pm\#\{\text{fitting orientations of }G\}\,\operatorname{id}_R .
$$

<a name="proof-prop:red-count"></a>

*Proof.*

Resolve each red edge in the composite $R\xrightarrow{i}W\xrightarrow{p}R$. The two choices give the two directions of that edge. A nonfitting term vanishes, and each fitting term gives the identity cylinder on $R$ with the same overall sign ([Rob15](#ref-Rob15), Lemmas 3.20–3.23). Freeness in [Lemma 2B.1](#lem:mixed-hom) carries Robert’s calculation from $\mathbb Q$ to $\mathbb Z$, also inside a larger web.

If $pi=c\,\operatorname{id}_R$ and $c$ is invertible, then $ip/c$ projects $W$ onto $R$.

<a name="sub:integral-pairing"></a> <a name="section-2D"></a>

### 2D. The integral pairing

Close the flower with its six arcs to find the ranks of the mixed Hom groups. See [Figure 14](#fig:flower-prism).

<a name="fig:flower-prism"></a>

**Figure 14.** Closing the flower with its matching puts one digon on each side of the outer hexagon. Each red arc belongs to the matching. Removing the six digons leaves the hexagonal prism. [Drawing](../Hexagonal_webs.pdf#page=11)

<a name="proof-thm:flower-pairing"></a>

*Proof of [Lemma 2A.1](#thm:flower-pairing).*

Apply [Lemma 2C.3](#prop:red-count) to the six petals. The two orientations in [Figure 1](#fig:flower) give $pi=\pm2\,\operatorname{id}_R$.

It remains to find the integral generators. By [Figure 14](#fig:flower-prism), $\langle \overline W R\rangle=[2]^6\langle P_6\rangle$, where $P_j$ denotes the closed prism on $j$ rungs. Resolve a side square. One term removes two rungs. The other has doubled end rungs and reduces by $j-2$ digon removals. Thus

$$
\langle P_2\rangle=[2]^2[3],\qquad
 \langle P_j\rangle=\langle P_{j-2}\rangle+[2]^{j-2}[3]\quad(j\ge4\text{ even}).
$$

The mixed bracket $[2]^6[3]([2]^4+2[2]^2)$ is monic of degree twelve. By [Lemma 2B.1](#lem:mixed-hom), each degree-zero mixed group is a copy of $\mathbb Z$. The double of $R$ is six circles, so $\operatorname{End}^0(R)=\mathbb Z\,\operatorname{id}_R$. Reflection gives $p$ and $i$ the same index $d$ in their respective groups. Hence $d^2\mid2$ and $d=1$.

Over a field the rank of this pairing counts unshifted copies of $R$. A shifted copy would require a negative-degree mixed map.

Over $\mathbb Q$ this gives Khovanov and Kuperberg’s smallest noncanonical web, with decomposition $W=(W-R)+R$, see ([KK99](#ref-KK99), Theorem 4).

<a name="sec:chains"></a> <a name="section-3"></a>

## 3. Overlapping flowers

This section is the main technical heart of the paper.

<a name="section-3A"></a>

### 3A. One octagon at each join

Start with two flowers whose red rings share one edge $AB$. The red vertices $A$ and $B$ stand for two blue hexagons. On the exposed side of $A$ insert two vertices and give each a leg. This turns $A$ into an octagon and leaves the red ring edges in place. See [Figure 15](#fig:theta).

<a name="fig:theta"></a>

**Figure 15.** The two-flower web has three fitting orientations, one for each bold route from $B$ to $A$. Thus $pi=\pm3\,\operatorname{id}$ on the reduced matching. Both ends of $AB$ have red degree three. The octagon $A$ has $8-2\cdot3=2$ gray legs and needs two outgoing arrows. The hexagon $B$ has no gray legs and needs one outgoing arrow. Each bivalent hexagon forces the next arrow along its route. [Drawing](../Hexagonal_webs.pdf#page=11)

<a name="statement-3A.1"></a>

**Definition 3A.1.** A marked chain $W_n$ consists of $n$ flowers joined as in [Figure 15](#fig:theta). In axial coordinates the centers are $(i,i)$, $0\le i<n$, and the six neighbor differences are $(\pm1,0),(0,\pm1),\pm(1,-1)$. Select the six neighbors of each center. Consecutive red rings share the edge between $(i,i+1)$ and $(i+1,i)$.

At each join mark one of these two faces, top or bottom. Subdivide its exposed side twice. Attach one leg to each new vertex and to every other bivalent perimeter vertex. The marked face is now an octagon.

The first flower has twelve legs. Each join adds four ordinary legs and two subdivision legs, giving $6n+6$ in all. The red faces of degree two and the marked octagons each have a gray pair. All other red faces have none. Each gray pair gives one matching arc. The gray pairs join consecutive legs and every vertex meets a selected face, so the reduction $R_n$ consists of $3n+3$ arcs. Its boundary signs depend on the marks.

<a name="section-3B"></a>

### 3B. Reading the ladder

A red path through bivalent hexagons is directed from end to end. Contracting each such path to one edge turns the chain into a ladder, as in [Figure 16](#fig:chain).

<a name="fig:chain"></a>

**Figure 16.** Five flowers, marked top, bottom, top, bottom. Suppressing the bivalent red paths gives the ladder below. Its arrows show one of the thirteen fitting orientations. [Drawing](../Hexagonal_webs.pdf#page=12)

For $n\ge3$ the contracted red graph has $n-1$ rungs and an extra route parallel to each end rung (see [Figure 16](#fig:chain)). The octagon needs two outgoing edges and its partner needs one. Thus a prefix of $j$ rungs has total outdegree $3j$ and contains $3j-1$ edges, for $1\le j<n-1$. Exactly one rail points out of the prefix.

Cut both rails between successive rungs. The state at this cut is $x=1$ if the top rail points right and $x=0$ if it points left. At an interior rung put $\varepsilon=1$ for a top mark and $0$ for a bottom mark. The indicator that the rung points down is $\varepsilon+x_{\rm left}-x_{\rm right}$. A transition is allowed when this indicator is $0$ or $1$. In the two interior matrices below, rows give the state on the left and columns the state on the right, in the order $0,1$. The end vectors count orientations of the two parallel routes.

<a name="eq:transfer"></a>

**Equation 3B.1.**

$$
\begin{array}{c|ccc}
 \text{mark}&\text{left end}&\text{interior rung}&\text{right end}\\ \hline
 \text{top}&(1,2)&U=\begin{pmatrix}1&1\\0&1\end{pmatrix}&(2,1)^{\mathsf T}\\
 \text{bottom}&(2,1)&D=\begin{pmatrix}1&0\\1&1\end{pmatrix}&(1,2)^{\mathsf T}.
\end{array}
$$

Multiplying the left row, the interior matrices and the right column gives the number of fitting orientations. Every such product is positive. Thus all the marked red graphs are exact.

<a name="statement-3B.2"></a>

**Example 3B.2.** The count in [Figure 16](#fig:chain) is $(1,2)DU(1,2)^{\mathsf T}=(3,5)(1,2)^{\mathsf T}=13$. With all marks on top the count is $(1,2)U^{n-3}(2,1)^{\mathsf T}=n+1$. The cycle and theta graph give $2$ and $3$ when $n=1,2$.

<a name="prop:scalars"></a>

**Lemma 3B.3.** The absolute scalars of minimal exact paired red graphs in non-elliptic planar webs are precisely the integers at least two.

<a name="proof-prop:scalars"></a>

*Proof.*

For an all-top chain, orient the outer cycle of the ladder coherently and every rung from top to bottom. This gives a fitting orientation, also for the theta graph, whose two outer routes form the cycle. The outer cycle reaches every contracted vertex, and restoring the directed paths preserves strong connectivity. The single flower is already a directed cycle.

On any proper nonempty subset, the prescribed outdegrees sum to more than the number of internal edges. Indeed, the strongly connected orientation has at least one edge leaving the subset. Its internal edges therefore cannot supply all the required arrows. Thus the all-top chain is minimal and realizes $n+1$.

Conversely, a minimal exact red graph has a strongly connected fitting orientation, see ([Rob15](#ref-Rob15), Lemma 4.14). Non-ellipticity forces each prescribed outdegree to be positive. Reverse a directed cycle to obtain a second orientation, and apply [(2C.4)](#eq:robert).

<a name="statement-3B.4"></a>

**Remark 3B.4.** If an exact red graph selects only hexagons, every vertex in a fitting orientation has outdegree one. Each component has a unique cycle, all tree edges point toward it, and the scalar has absolute value $2^{\#\mathrm{components}}$. The octagon in [Figure 15](#fig:theta) is what lets three appear.

<a name="section-3C"></a>

### 3C. Cutting off a prism

Glue the matching to the marked chain and remove the boundary digons. A three-edge cut removes one flower at a time. See [Figure 17](#fig:prism).

<a name="fig:prism"></a>

**Figure 17.** Cut the closed web along the dashed line. The three cut signs agree. Replacing the left piece by a tripod, in red on the right, removes one flower. [Drawing](../Hexagonal_webs.pdf#page=13)

<a name="lem:chain-closure"></a>

**Lemma 3C.1.** For every marking, $\langle \overline W_n R_n\rangle$ is monic of degree $6n+6$. More precisely,

$$
\langle \overline W_n R_n\rangle=[2]^{3n+3}([2]^3+2[2])^{n-1}[3]([2]^4+2[2]^2).
$$

<a name="proof-lem:chain-closure"></a>

*Proof.*

Remove the $3n+3$ boundary digons. At a marked side this erases both new vertices, so the resulting web $Q_n$ is independent of the marks. We have $Q_1=P_6$. For $n\ge2$ make the cut in [Figure 17](#fig:prism), isolating the first inner hexagon and its five rim vertices. The web space on three equal signs is spanned by a tripod. Closing the piece by that tripod gives $P_6$, while the tripod closes with itself to give $[2][3]$. Hence

$$
\langle Q_n\rangle=\frac{\langle P_6\rangle}{[2][3]}\langle Q_{n-1}\rangle
           =([2]^3+2[2])\langle Q_{n-1}\rangle.
$$

Restoring the digons gives the asserted formula and degree.

<a name="section-3D"></a>

### 3D. Why the foams are generators

Three all-top flowers give $pi=\pm4\,\operatorname{id}$. The index argument for one flower still allows each foam to be twice a generator. A coloring rules this out. The same coloring works for all the chains below. Cf. [Figure 18](#fig:colored-three).

<a name="fig:colored-three"></a>

**Figure 18.** Three all-top flowers. The long arcs have colors $\alpha=0$ and $\beta=1$, alternating across the red graph. A boundary leg and an edge between selected faces both have color $\zeta$. [Drawing](../Hexagonal_webs.pdf#page=14)

As in [Section 2C](#sub:red-graph), $p:W\to R$ is the reduction foam and $i:R\to W$ is its reflection.

<a name="lem:pigments"></a>

**Lemma 3D.1.** Let the red graph be exact, paired and bipartite, with matching reduction $R$. Suppose each selected face has external degree zero or two. On every face of external degree two, the two gray ends cut off an arc containing no red contact. Call this arc short and its complement long. If $\langle \overline W R\rangle$ is monic of degree equal to the number of legs, $i$ and $p$ generate their integral degree-zero Hom groups.

<a name="proof-lem:pigments"></a>

*Proof.*

Use the universal foam relations over $\mathbb Z[a,b,c]$, with the parameters in degrees $2,4,6$. Circle, digon and square removal give a free graded mixed Hom with the same shifts as in [Lemma 2B.1](#lem:mixed-hom), cf. ([MV07](#ref-MV07), Lemma 2.9). There is one degree-zero generator and none below it. The parameters have positive degree and cannot contribute in degree zero, so setting $a=b=c=0$ is an isomorphism there. An integer dividing $i$ must divide its universal lift as well.

Choose the dot polynomial $P(X)=X(X-1)(X-\zeta)$ over $\mathcal O=\mathbb Z[\zeta]/(\zeta^2-\zeta+1)$. All root differences are units since $\zeta(1-\zeta)=1$. We can thus project a strand onto any one of the three colors using $e_x=\prod_{y\ne x}(X-y)/(x-y)$. The two local evaluations in [Figure 19](#fig:local-colors) are units. The circle reads off the $X^2$ coefficient of $e_x$. For the zip followed by its reflection, the integral foam relation (RD) gives $\pm(x-y)$ on colors $x\ne y$ ([MV07](#ref-MV07), Lemma 2.3 and the calculation after (9)). The only denominators in these evaluations come from the root differences in the projectors, all units in $\mathcal O$.

<a name="fig:local-colors"></a>

**Figure 19.** A zip followed by its reflection gives $\pm(x-y)$ for distinct colors. The gray legs of a digon agree, and closing a circle of color $x$ gives $\pm1/P'(x)$. [Drawing](../Hexagonal_webs.pdf#page=14)

Use the bipartition to color the long arcs and circles $0$ or $1$. Give each short arc the other color and each gray strand the color $\zeta$. At a red contact the two smoothing strands now have distinct colors. Dot migration forces $\zeta$ on the restored edge. This determines the colors throughout the reduction, see ([Rob15](#ref-Rob15), Definition 3.13). Unzipping a red edge preserves the branch colors, unzipping a digon leaves a gray strand and a circle, and the last steps cap the circles.

Let $E_W,E_R$ be the products of the edge projections. Dot migration lets us insert the induced projector at every intermediate web. In $E_RpE_WiE_R$ we can therefore pair each step with its reflection, starting at $W$. Each pair contributes a unit, so the result is $uE_R$ for a unit $u\in\mathcal O$. Closing the colored matching gives a unit again. Any integer dividing $i$ divides this evaluation. Since $\mathcal O$ is free on $1,\zeta$ over $\mathbb Z$, that integer is $\pm1$. Reflect to get the assertion for $p$.

For $W_n$ the red graph is a union of even cycles glued along edges. At an ordinary ring face the short arc is the middle of its three exposed sides. At a marked join it is the middle third of the subdivided side. Its unmarked neighbor gives a circle. Thus [Lemma 3C.1](#lem:chain-closure) and [Lemma 3D.1](#lem:pigments) apply to every marking. In particular the full matrix for [Figure 18](#fig:colored-three) is $(\pm4)$.

<a name="section-3E"></a>

### 3E. The endomorphism ring

Choose the sign of $p$ so that $pi=\lambda\,\operatorname{id}_{R_n}$, where $\lambda$ is the positive orientation count. The other composite, $z=ip$, is an endomorphism of $W_n$.

<a name="thm:chain-order"></a>

**Lemma 3E.1.** We have $\operatorname{End}^0(W_n)\mathrel{\cong}\mathbb Z[z]/(z^2-\lambda z)$. Over a field, $W_n$ is indecomposable if the characteristic divides $\lambda$. Otherwise it has two nonisomorphic indecomposable summands, $R_n$ and its complement.

<a name="proof-thm:chain-order"></a>

*Proof.*

The double calculation in [Appendix C](#app:double) gives $\operatorname{End}^{<0}(W_n)=0$ and $\operatorname{rank}\operatorname{End}^0(W_n)=2$. Thus degree-zero endomorphisms lift uniquely to the universal category, as in [Lemma 3D.1](#lem:pigments). The boundary colors on $E_W$ force the matching projection $E_R$ in a composite through $R_n$. Hence

$$
E_RpE_WzE_WiE_R=(E_RpE_WiE_R)^2=u^2 E_R.
$$

Closing the matching again gives a unit, so $z$ is primitive.

Over $\mathbb Q$ the projector $z/\lambda$ splits off $R_n$. Its complement is nonzero since $W_n$ and $R_n$ have degree-zero endomorphism ranks two and one. Thus $1,z$ span the rational algebra $\mathbb Q^2$, where they are $(1,1)$ and $(\lambda,0)$. Each integral endomorphism satisfies the monic characteristic polynomial of its regular action, so both its coordinates are integers.

Let $h\mathbb Z$ be the subgroup of differences of the two coordinates of integral endomorphisms. Subtracting diagonal elements gives $(h,0)$ in the ring. Hence $h\mid\lambda$, and the primitivity of $(\lambda,0)$ forces $h=\lambda$. Thus $1,z$ generate the ring, with $z^2=\lambda z$. Over a field this ring is local when $\lambda=0$ and a product of two fields otherwise. In the latter case the two unshifted projectors are $z/\lambda$ and $1-z/\lambda$.

<a name="section-3F"></a>

### 3F. How short can a chain be?

A chain in the following two results has only ordinary joins. The extra rail hexagon in [Section 3G](#sub:binary) will give a different way to shorten it.

<a name="thm:prime"></a>

**Lemma 3F.1.** Every $h\ge2$ occurs as the full pairing $(\pm h)$ of a marked chain. For large $h$, $O(\log h\log\log h)$ flowers suffice, and $O(\log p)$ suffice for a density-one set of primes $p$. The bounds also hold with all legs positive and the reduction a product of consecutive tripods.

<a name="proof-thm:prime"></a>

*Proof.*

First take $h-1$ all-top flowers. The count is $h$, and [Lemma 3D.1](#lem:pigments) gives the full pairing.

For the size bound, write $h/s=[a_1;\ldots,a_k]$ in lowest terms and let $S$ exchange the two coordinates. Write $e_1,e_2$ for the standard basis columns. Then $h$ is the top-left entry of $\prod_j U^{a_j}S$. Since $SUS=D$, this is an alternating word in powers of $U,D$, evaluated against $e_1$ if $k$ is even and $e_2$ if $k$ is odd. We may suppose the end digits are at least two: replace $h/s$ by $h/(h-s)$ if the first digit is one, and absorb a final one into the preceding digit. When $k\ge2$, take $e_1^{\mathsf T}U^2=(1,2)$ as the initial row and $D^2e_1=(1,2)^{\mathsf T}$ or $U^2e_2=(2,1)^{\mathsf T}$ as the final column in [(3B.1)](#eq:transfer). This uses $\sum_j a_j-1$ flowers. If $k=1$, the all-top chain already has that length.

Aistleitner, Borda and Hauke find reduced fractions of denominator $h$ with digit sum $O(\log h\log\log h)$ ([A+24](#ref-ABH24), corollary to Theorem 1). Take reciprocals. For a density-one set of primes the partial quotients may be bounded uniformly ([Wil17](#ref-Wil17), Appendix A, Corollary A.3). Fibonacci growth of the continuant then gives digit sum $O(\log p)$. The two end adjustments preserve these bounds.

For an all-positive boundary, graft a fork to each negative end of $W_n$ and $R_n$ as in [Figure 20](#fig:fork-arc). Each arc of $R_n$ becomes a tripod, giving $3n+3$ consecutive tripods on $9n+9$ legs. Each fork adds a leg and a digon to the mixed and reduced self-closures. Their normalized brackets gain a factor $v[2]=1+v^2$, so the degree-zero ranks stay one. The extended foams have the same scalar. Graft the reflected forks back. Integral digon removal gives two shifted copies of each old negative strand. Between corresponding summands the extended foam restricts to the original generator, so it is primitive.

<a name="fig:fork-arc"></a>

**Figure 20.** A fork at the negative end turns one matching arc into an all-positive tripod. Grafting the reflected fork onto the two new ends gives a digon. Removing it recovers the arc in shifts $-1$ and $1$. [Drawing](../Hexagonal_webs.pdf#page=15)

<a name="statement-3F.2"></a>

**Example 3F.2.** The continued fraction $[2;1^{42},2]$, with $42$ consecutive ones, gives $F_{47}=2\,971\,215\,073$ on $45$ flowers.

Write $v_p(h)$ for the exponent of $p$ in a nonzero integer $h$.

<a name="cor:log-prime"></a>

**Lemma 3F.3.** For $h\ge2$, an ordinary chain of $O(\log h)$ flowers has full pairing $(\pm\lambda)$ with $v_p(\lambda)=v_p(h)$ at every $p\mid h$. This also holds with all legs positive.

<a name="proof-cor:log-prime"></a>

*Proof.*

Put $L=h\prod_{p\mid h}p\le h^2$. Every element of $\operatorname{SL}_2(\mathbb Z/L\mathbb Z)$ is represented by a positive word in $U,D$ (with no inverse letters) of length $O(\log h)$. For prime modulus this positive-word argument appears in ([BT26](#ref-BT26)). Indeed, Selberg expansion for $U^{\pm1},D^{\pm1}$ gives growth for the positive and negative balls separately, since $|gA\setminus A|=|g^{-1}A\setminus A|$ by ([Lub12](#ref-Lub12), Corollary 2.13). The positive ball from the identity and the negative ball from the target each exceed half the group in $O(\log h)$ steps, so they meet.

Take top and bottom end marks, giving $\lambda=(U^2MD^2)_{11}$ in [(3B.1)](#eq:transfer). Choose $M$ to represent $U^{-2}\begin{pmatrix}h&-1\\1&0\end{pmatrix}D^{-2}$ modulo $L$. Then $\lambda\equiv h\pmod{p^{v_p(h)+1}}$ for each $p\mid h$. Apply [Lemma 3D.1](#lem:pigments) and graft forks as above.

<a name="prop:size"></a>

**Lemma 3F.4.** The largest scalar of an $n$-flower chain is $F_{n+2}$, where $F_1=F_2=1$. In a connected non-elliptic planar web with $b$ legs, each odd prime divisor of an exact red graph scalar is $\leq 2^{b-2}$.

<a name="proof-prop:size"></a>

*Proof.*

Sort the initial row as $1,2$. Each interior matrix adds one entry to the other. After $j$ steps the sorted coordinates are at most $F_{j+2},F_{j+3}$. Keeping the larger entry each time attains both. The best end mark gives $F_{j+2}+2F_{j+3}=F_{j+5}$, with $j=n-3$. The cycle and theta graph settle $n=1,2$.

For a connected red component $G$, put $\kappa(G)=\sum_f(k_f-3)$, summed over its selected $2k_f$-gons. Summing outdegrees gives $|E(G)|=|V(G)|+\kappa(G)$. Orient the $1+\kappa(G)$ edges outside a spanning tree. Removing leaves then forces every tree edge, so the scalar of $G$ is at most $2^{1+\kappa(G)}$.

All bounded faces have at least six sides. If $d_\infty$ is the length of the outer face walk, Euler’s formula and trivalence give

$$
\kappa(G)\le \sum_{f\text{ bounded}}(k_f-3)=2b-3-d_\infty/2\le b-3,
$$

since each leg occurs twice on the outer walk. The full scalar is the product of the component counts. A prime divisor divides one of them.

In particular a prime $p$ occurs to valuation one already on a chain of logarithmic boundary size (take $h=p$ in [Lemma 3F.3](#cor:log-prime)). The order in $\log p$ is optimal.

<a name="sub:binary"></a> <a name="section-3G"></a>

### 3G. A hexagon on one rail

Recall that the two entries of a transfer row count partial orientations with the top rail pointing left and right, respectively. A bottom-marked interior rung sends $(h,1)$ to $(h+1,1)$. The extra hexagon in [Figure 21](#fig:rail-choices) lets the same chain double a number.

<a name="fig:rail-choices"></a>

**Figure 21.** Read the top rail from left to right. A leftward rail has two extensions across the hexagon, a rightward rail has one. The filled vertex $X$ needs two outgoing arrows, the open vertex $Y$ one. [Drawing](../Hexagonal_webs.pdf#page=16)

Insert red vertices $X,Y$, in that order, on a top rail between rungs. Keep the edge $XY$ and add a second path from $X$ to $Y$ around the outside of the rail. Its five edges complete the hexagon. Prescribe outdegree two at $X$ and one at $Y$ and at the four new bivalent vertices. Each route between $X$ and $Y$ is coherently oriented. The rail therefore leaves the hexagon in the direction in which it entered. The three choices in the picture give $A=\operatorname{diag}(2,1)$ in the state order of [(3B.1)](#eq:transfer). Thus the two moves on a row are

$$
(h,1)A=(2h,1),\qquad (h,1)D=(h+1,1).
$$

For successive $A$’s, use the remaining exterior edge towards the next base vertex.

<a name="ex:binary-thirteen"></a>

**Example 3G.1.** To make $13$, write $13-2=1011_2$. The initial $10$ gives the row $(2,1)$. Each remaining bit is a $1$, so double and add one twice. The first entry runs through

$$
2\xrightarrow{A}4\xrightarrow{D}5\xrightarrow{A}10\xrightarrow{D}11.
$$

The right cap evaluates $(11,1)(1,2)^{\mathsf T}=13$. The two $A$’s and two $D$’s are visible in [Figure 22](#fig:binary).

<a name="fig:binary"></a>

**Figure 22.** The red graph for $13$ and its $56$-leg web. In the upper picture the two hexagons above the rail double the first entry. Filled vertices have outdegree two, all others have outdegree one. Below, each pair of neighboring legs comes from a single corner. [Drawing](../Hexagonal_webs.pdf#page=17)

We now start with the red graph and build the web around it. The graph dissects a polygon. Inserting a hexagon lengthens its neighbor by two sides, so every cell has even perimeter at least six. At a vertex of degree $d$, mark the corner if its prescribed outdegree is $d-1$. An unmarked corner has prescribed outdegree $d-2$. Cf. [Figure 23](#fig:red-corner).

<a name="fig:red-corner"></a>

**Figure 23.** A corner between cells $C_1,C_2$ gives a hexagon. Marking the corner adds two legs and makes it an octagon. [Drawing](../Hexagonal_webs.pdf#page=17)

Draw a cycle inside each cell and a rim cycle outside the polygon, with one vertex opposite each side. Across each side join the two facing vertices. This gives a closed trivalent web $Q$. Around a degree-$d$ corner its face alternates $d$ joining edges with $d$ cycle edges. Its $2d$ sides require $d-2$ outgoing red arrows by [Definition 2C.2](#def:red-fitting). At a marked corner subdivide the rim edge twice and give each new vertex a leg. This makes $2d+2$ sides and raises the requirement to $d-1$.

Select the faces around the corners. The faces at $u$ and $v$ share the joining edge across $uv$ exactly when $uv$ is a side of the dissection. This recovers the red graph. Each bivalent corner is marked, and the other bounded faces are the polygon cells. Hence the web is connected, bipartite and non-elliptic. Each marked corner reduces to one arc. For $13$, all $22$ bivalent corners and six of the twelve trivalent corners are marked. These are the $28$ arcs on the $56$ legs of [Figure 22](#fig:binary).

<a name="lem:polygon-closure"></a>

**Lemma 3G.2.** For such a dissection with $V$ vertices, $F$ cells and a fitting orientation, the web has $2(V-F+1)$ legs. The absolute entry of its full integral degree-zero pairing with the matching is the number of fitting orientations.

<a name="proof-lem:polygon-closure"></a>

*Proof.*

Write $s$ for the number of marked vertices and $E$ for the number of edges. Summing outdegrees gives $E=2E-2V+s$. Euler’s formula then gives $s=V-F+1$.

The mixed closure has $s$ boundary digons. Removing them leaves $Q$. The adjacency graph of the polygon cells is a tree. A leaf of perimeter $\ell$ cuts off a cycle and $\ell-1$ vertices of the outer rim along three edges, as in [Figure 17](#fig:prism). Their three signs agree by conservation. Closing this piece with a tripod gives the prism $P_\ell$, and replacing it by the tripod removes the leaf. Thus

$$
\langle Q\rangle=[2][3]\prod_f\frac{\langle P_{\ell_f}\rangle}{[2][3]},
 \qquad \sum_f\ell_f=V+2(F-1).
$$

The prism recurrence in [Section 2](#sec:flower) makes $\langle P_\ell\rangle$ monic of degree $\ell$ for even $\ell\ge6$. Hence $\langle Q\rangle$ is monic of degree $3+\sum_f(\ell_f-3)=s$. Restoring the digons gives a monic mixed bracket of degree $2s$. The dissection is bipartite, and each gray pair cuts off a short outer arc. By [Lemma 3D.1](#lem:pigments) the two reduction foams are integral generators. Their composite is given by [(2C.4)](#eq:robert).

<a name="proof-thm:integer-pairings"></a>

*Proof of [Theorem 1B.1](#thm:integer-pairings).*

The ring and the theta graph give $n=2,3$. For $n\ge4$ mark all the rungs on the bottom, including both ends. Start with $(2,1)$ and read $n-2$ in binary. Its first two bits are $10$ or $11$. For $10$ keep the initial row, and for $11$ apply $D$. For each further bit apply $A$ if it is zero and $AD$ if it is one. After reading a prefix of value $h$ the row is $(h,1)$. The right cap pairs $(h,1)$ with $(1,2)^{\mathsf T}$. This adds two, giving the desired pairing by [Lemma 3G.2](#lem:polygon-closure).

Reflect the strongly connected fitting orientation of the all-top chain from [Lemma 3B.3](#prop:scalars). Each inserted hexagon retains a route in the old rail direction. The other route either runs parallel to it or completes a directed cycle, so all new vertices belong to the same strongly connected component. Every proper nonempty vertex subset therefore has an outgoing edge. As in [Lemma 3B.3](#prop:scalars), this proves minimality.

If $n-2$ has $\ell$ bits, the construction uses $\ell-2$ letters $A$ and at most $\ell-1$ letters $D$. The initial three flowers have $24$ legs, and $A,D$ add ten and six legs, respectively. Thus $b\le16\ell-2$, and the number of faces is also $O(\ell)$. Denote the resulting signed web and matching by $W(n)$ and $R(n)$, including the ring and theta constructions for $n=2,3$. The argument $n$ specifies the pairing count, while the subscript in $W_n,R_n$ counts flowers. This proves [Theorem 1B.1](#thm:integer-pairings).

Conversely, the spanning-tree bound in the proof of [Lemma 3F.4](#prop:size) gives $n\le 2^{b-2}$ for a connected exact red graph. Grafting the forks of [Lemma 3F.1](#thm:prime) gives the all-positive version. The endomorphism ring follows in [Lemma 3G.3](#cor:binary-order).

<a name="cor:binary-order"></a>

**Lemma 3G.3.** For the signed binary web $W(n)$,

$$
\operatorname{End}^{<0}(W(n))=0,\qquad \operatorname{End}^0(W(n))\cong\mathbb Z[z]/(z^2-nz).
$$

Over a field, $W(n)$ is indecomposable if the characteristic divides $n$. Otherwise it has two indecomposable summands, the matching $R(n)$ and its complement.

<a name="proof-cor:binary-order"></a>

*Proof.*

The bracket of the double has degree equal to the number of legs and leading coefficient two (see [Section CD](#app:four-rails)). Thus [Lemma 2B.1](#lem:mixed-hom) gives degree-zero rank two and vanishing in negative degree. Normalize $pi=n\,\operatorname{id}_{R(n)}$. The pigment calculation of [Lemma 3D.1](#lem:pigments) and the order argument of [Lemma 3E.1](#thm:chain-order) now apply to $z=ip$.

<a name="sec:flags"></a> <a name="section-4"></a>

## 4. From flowers to Schubert torsion

We prepare now the proof of [Theorem 1C.1](#thm:flags).

<a name="section-4A"></a>

### 4A. One flower gives Braden's hexagon

Start at the red mark in [Figure 24](#fig:two-flags). Writing $1$ for a positive leg and $2$ for a negative leg gives $221122112211$ around the flower. The cut divides the boundary into two halves, one for each flag, as described in [Section 4B](#sub:two-flags). The first six weights sum to ten, so both flags lie in a space of dimension $3\cdot6-10=8$. This puts the two permutations in $S_8$.

<a name="fig:two-flags"></a>

**Figure 24.** The cut of the flower $W$ and the matching $R$. Read the boundary weights clockwise from the red mark. On the right the two flags meet in dimension eight, with arrows denoting inclusions. [Drawing](../Hexagonal_webs.pdf#page=19)

<a name="ex:flag-braden"></a>

**Example 4A.1.** The depth of a face is the fewest web edges one must cross to reach it from the marked sector inside the disk. Reading the boundary sectors from the cut back to itself gives depths $0123444443210$ for $W$ and $0121212121210$ for $R$. If the depth changes by $\delta$ at leg $i$, put $i$ in column $2-\delta$ at a positive leg and in the two columns other than $2+\delta$ at a negative leg ([Rus13](#ref-Rus13), Theorem 1 and the paragraph following it), ([M+14](#ref-MPT14), Lemma 4.3). The first leg is negative and raises the depth by one, so $1$ goes in columns one and two of both signed tableaux in [Figure 25](#fig:braden). They label the two characteristic-zero summands of $W$ ([KK99](#ref-KK99), Theorem 4), ([M+14](#ref-MPT14), Theorem 5.31). The rule in [Lemma 4B.1](#lem:rectangle-two-rsk) gives the middle tableaux. The two permutations are Braden’s $x<w$ ([WB12](#ref-WB12), Appendix A, Theorem A.14). In characteristic two the matching ceases to split off. Here the full change of basis is

$$
{}^2\underline H_w=\underline H_w+\underline H_x
$$

by ([JW17](#ref-JW17), §5.6). The nil Hecke calculation gives the one-by-one local form $(2)$ ([HW18](#ref-HW18), §6.2.1).

<a name="fig:braden"></a>

**Figure 25.** From the matching $R$ and the flower $W$ to Braden's pair. The middle tableaux determine the dots by inverse RSK. Read each dot's height from below, going left to right. [Drawing](../Hexagonal_webs.pdf#page=19)

<a name="sub:two-flags"></a> <a name="section-4B"></a>

### 4B. Two flags from a signed web

Suppose that the $2r$ legs come in adjacent pairs of opposite signs around the disk. Number them clockwise from the cut. Put $B=2r$ and write $[B]=\{1,\ldots,B\}$. The boundary weight is $\nu=(\nu_1,\ldots,\nu_B)$, with $\nu_i=1$ on positive legs and $\nu_i=2$ on negative legs. Its entries sum to $3r$. The skew Howe highest weight is $\Lambda=(3^r,0^r)$. Orient the type $A_{2r-1}$ quiver towards vertex $r$ and put

$$
\beta_i=\sum_{j\le i}(\Lambda_j-\nu_j),\qquad
 D=\beta_r=3r-\sum_{j\le r}\nu_j .
$$

The dimension vector is $\beta=(\beta_1,\ldots,\beta_{2r-1})$. Put a space $V_i$ of dimension $\beta_i$ at vertex $i$. On the open set $U$ where every arrow is injective, the two arms give partial flags in the $D$-dimensional space $V_r$. Conversely, choosing frames for the proper subspaces of both flags recovers the quiver representation. This frame bundle identifies the equivariant sheaf categories, cf. ([Wil14](#ref-Wil14), §4.1).

Fix the left flag. Number permutation positions by successive increments of the right flag. For the tableau rule, allow any rectangle $(d^r)$ and content $\nu$ of total size $dr$ on $[B]$. In the construction above take $\Lambda=(d^r,0^r)$ and $D=dr-\sum_{j\le r}\nu_j$. For a rectangular semistandard crystal label $T$ of this shape and content, let $w_T$ be the longest element of its two-flag double coset in $S_D$.

<a name="lem:rectangle-two-rsk"></a>

**Lemma 4B.1.** Write $[r]=\{1,\ldots,r\}$. For each column $C$ of $T$, from right to left, form the increasing rows

$$
[r]\setminus C,\qquad \{B+1-j\mid j\in C,\ j>r\}.
$$

Stack the nonempty rows in each array. Number its boxes from $1$ to $D$ in order of entry, breaking ties from top to bottom. The two arrays are the insertion and recording tableaux of $w_T$. Every decreasing subsequence of $w_T$ has length at most $d$.

<a name="proof-lem:rectangle-two-rsk"></a>

*Proof.*

Kwon’s recording tableau uses the entries $>r$. Its partner uses the barred entries of $[r]$ missing from each column ([Kwo18](#ref-Kwo18), (3.4), (5.5)–(5.7)). Rotate and transpose, remove the bars on the left and reverse the alphabet on the right. This gives the displayed rows. Reverse column insertion becomes row insertion with weak bumping ([Kwo18](#ref-Kwo18), (3.1)–(3.3)). The multiplicity $c_{ij}$ counts copies of the quiver interval supported on vertices $i,\ldots,j-1$. Each copy contributes $i$, in decreasing order of $j$ and then of $i$. Indeed, the right flag meets the intervals in decreasing order of right endpoint.

The longest representative uses the available values of each block largest first. Ordinary row insertion on those values induces weak bumping on the block indices. Equal insertion letters therefore standardize from top to bottom. The same holds on the recording side since each position block is decreasing. There is at most one row per column of $T$.

For the matching $R$ in [Figure 25](#fig:braden), the rightmost signed column is $(3,5,7,9,11,12)$. With $r=6$ and $B=12$, this gives the first row $(1,2,4,6)$ in both arrays. Numbering all eight boxes in each array changes this row to $(1,2,5,8)$, as drawn.

<a name="section-4C"></a>

### 4C. Why the labels survive

Let $R(\beta)$ be the KLR algebra for the dimension vector $\beta$ and $R^\Lambda(\beta)$ its cyclotomic quotient. For the $3r$-slot action of ([M+14](#ref-MPT14)), pad both $\nu$ and $\Lambda$ with $r$ trailing zeros. The resulting zero tail in $\Lambda-\nu$ leaves the quiver in [Section 4B](#sub:two-flags).

<a name="lem:integral"></a>

**Lemma 4C.1.** The integral signed web algebra at $\nu$ and $R^\Lambda_{\mathbb Z}(\beta)$ have equivalent graded projective categories. On word projectives the equivalence commutes with base change and subsequent idempotent splitting.

<a name="proof-lem:integral"></a>

*Proof.*

Let $T_\nu$ be the sum of lowering words from the empty web, with the shifts of the foam action. The empty web represents the highest-weight generator $1_\Lambda$. Set the positive-degree sphere parameters to zero. Use the dots and crossings of ([L+15](#ref-LQR15), Proposition 3.8) and the cup and cap signs in its Table 1. Facets of thickness $0$ or $3$ are erased, and each generator is zero or an integral foam with sign. Our $F_i$ is their $E_i$, moving one unit from $i$ to $i+1$. Reversing a quiver edge changes the sign of one ordered crossing. The relations are equalities of integral diagrams, with the fake bubbles defined recursively by signed sums ([L+15](#ref-LQR15), §2.1.4). The rational equalities thus hold over $\mathbb Z$ by freeness of the foam Hom groups. From the empty web the only possible first lowering is at $r$, where $(3,0)$ becomes $(2,1)$. The first dot acts on a thickness-one facet and its cube vanishes at this specialization. This gives the cyclotomic relation for $\Lambda=3\omega_r$ and hence the map

$$
R^\Lambda_{\mathbb Z}(\beta)\longrightarrow\operatorname{End}^\bullet(T_\nu)
$$

with projectives taken on the left, using diagram reflection to identify the algebra with its opposite.

The circle, digon and square splittings hold integrally, as do the divided-power splittings given by the nilHecke idempotents. Thus the strong action specializes over every field, including characteristics two and three ([L+15](#ref-LQR15), §2.1, Lemma 3.7 and Proposition 3.8). The slot thicknesses lie between zero and three, so the action is integrable. The raising operators kill the empty web, whose endomorphism ring is the ground field in degree zero. Brundan identifies the Khovanov–Lauda and Rouquier presentations ([Bru16](#ref-Bru16)), so Rouquier’s fully faithful highest-weight functor applies. It makes the displayed map an isomorphism over each field ([Rou12](#ref-Rou12), §4.3.4, Theorems 4.24–4.25). Both integral sides are finite free, the cyclotomic side by specialization of the universal finite projective algebra ([Rou12](#ref-Rou12), §4.4.3). The map is thus an isomorphism over $\mathbb Z$.

At the signed weight $\nu$, each non-elliptic basis web $W$ is a monomial $F_{i_s}^{(a_s)}\cdots F_{i_1}^{(a_1)}1_\Lambda$ in divided lowering operators ([Tub20](#ref-TubbenhauerGln), Corollary 4.11). Expanding the powers gives an ordinary word in $T_\nu$ with spider expansion $(\prod_j[a_j]!)W$. Circle, digon and square removal lift to integral direct-sum decompositions. By independence of the web basis, their summands are precisely the shifts of $W$ counted by this Laurent polynomial. These splittings survive over every residue field. For an integral web $W$, let $I\subset\operatorname{End}^0(W)$ consist of maps factoring through sums of shifts of $T_\nu$. Base change for Hom gives the identity in the image of $I$ modulo each prime. The finitely generated abelian group $\operatorname{End}^0(W)/I$ vanishes modulo every prime, hence vanishes. The integral words generate as well.

<a name="lem:dynkin"></a>

**Lemma 4C.2.** The inflated cyclotomic simples have the same orbit labels in characteristics zero and $p$. All these orbits lie in $U$.

<a name="proof-lem:dynkin"></a>

*Proof.*

In characteristic zero the quotient categorifies $u\mapsto u1_\Lambda$ and sends a canonical basis element to a canonical basis element or zero ([Web15](#ref-Web15), Theorem 8.5). By adjunction and locality an indecomposable projective survives precisely when its head factors through the quotient. Its label therefore lies in the image of $B(\Lambda)\hookrightarrow B(\infty)$ at $\nu$. For a word adapted by successive sinks, the Lusztig datum $c_{ij}$ counts indecomposable intervals $[i,j-1]$ ([Kat14](#ref-Kat14), Theorem 4.3). For the rectangle $(3^r)$ both auxiliary shapes in Kwon’s formula are empty. Thus $c_{ij}=0$ unless $i\le r<j$ ([Kwo18](#ref-Kwo18), (5.4)–(5.7) and Theorem 5.4). Every interval contains the sink, so every arrow is injective. Here Kato’s descending flag reads Williamson’s increasing flag in reverse quotient order. Applying $F_{i_1}$ first gives $F_{i_k}\cdots F_{i_1}1_\Lambda$.

Order the orbits by closure. Over a splitting modular system normalize the projective so that its parity sheaf restricts on the dense orbit $C$ to the constant sheaf shifted by $\dim C$. In the generic fiber the summand with that label occurs once and unshifted, and the other summands have smaller support. Hence the projective decomposition matrix is unitriangular ([Wil14](#ref-Wil14), Theorems 3.2–3.4 and (3.1)). By Brauer reciprocity each generic simple reduces with its own label among its factors ([Wil14](#ref-Wil14), Lemma 2.1). A cyclotomic simple has a lattice over the quotient, so every modular factor is cyclotomic. The generic labels are therefore among the modular ones. Both sets have size $\dim V(\Lambda)_\nu$ ([Rou12](#ref-Rou12), Theorem 4.24).

<a name="section-4D"></a>

### 4D. The missing matching

Write $[\underline H_x]$ for the coordinate at $x$ in the ordinary Kazhdan–Lusztig basis. Suppose the matching $R$ consists of $r$ adjacent arcs, both mixed Hom groups for $R,W$ vanish in negative degree and their full degree-zero pairing is $(\lambda)$, where $\lambda>0$ after choosing the sign of one generator.

<a name="prop:fixed-parabolic-correction"></a>

**Lemma 4D.1.** Cut between two matched pairs (an aligned cut). Write $D=3k+e$, $0\le e<3$, and let $x$ reverse each of the first $k$ triples and the final block of size $e$. For every prime $p\mid\lambda$ there is a $4321$-avoiding $w>x$ in $S_D$ with $[\underline H_x]\,{}^p\underline H_w=1$.

<a name="proof-prop:fixed-parabolic-correction"></a>

*Proof.*

To read the matching tableau, graft a fork at every negative end. The flag dimension still comes from the original signed boundary. The forked matching is a product of consecutive tripods. Row $i$ of the signed tableau is $(2i-1,2i,2i)$ or $(2i-1,2i-1,2i)$ according to the signs of the pair ([M+14](#ref-MPT14), Definition 4.1 and Lemma 4.3). In [Lemma 4B.1](#lem:rectangle-two-rsk) pairs whose entries are both at most $r$ give full insertion columns, and those whose entries are both greater than $r$ give full recording columns. A pair straddling the midpoint contributes the remaining $e$ boxes. Both tableaux fill their columns consecutively downwards, hence give $x$.

Over characteristic zero the pairing splits off $R$ once. Modulo $p$ it splits off no copy. Negative-degree vanishing rules out shifts. Since $\operatorname{End}^0(R)$ consists of scalars, $R$ is indecomposable over both fields and retains its label by [Lemma 4C.2](#lem:dynkin). Lift a modular decomposition of $W$ over a complete valuation ring. Exactly one summand, of some label $b$ different from the label of $R$, contributes the generic copy of $R$. Inflation to $R(\beta)$ leaves the submodules of a cyclotomic lattice unchanged. Graded Brauer reciprocity gives the same multiplicity for the Dynkin projectives. The multiplicity polynomial for the intersection complex of $R$ in the generic fiber of the self-dual parity sheaf with label $b$ is symmetric and has nonnegative coefficients. Its value at one is one, so it is the constant one.

Both labels belong to $U$ by [Lemma 4C.2](#lem:dynkin). Restriction to $U$ preserves the surviving indecomposable parity sheaves ([J+14](#ref-JMW14), Proposition 2.11) and the rational intersection complexes. Descending to two partial flags therefore preserves the coefficient.

Finally refine either flag by a flag bundle $f$. Smooth pullback preserves parity ([J+14](#ref-JMW14), Proposition 4.10) and the flag-bundle formula makes $f_*f^*E$ a sum of shifts of $E$. The pullback is shifted rank-one constant on the connected inverse image of the dense stratum of $\operatorname{supp}(E)$. Only one summand can meet it, so every extra summand lies over the boundary. On each connected flag fiber an extra summand restricts to a sum of constant shifts by Krull–Schmidt. If this restriction is nonzero, proper base change gives a nonzero boundary summand of $f_*f^*E$, which is impossible. Thus normalized pullback preserves indecomposability and takes rational intersection complexes to the longest representatives. The coefficient survives in the full flag. The upper label $w$ avoids $4321$ by [Lemma 4B.1](#lem:rectangle-two-rsk).

The preceding lemma finds an upper label for each $p\mid\lambda$. For a chain or binary web, the two generic summands identify the same upper label $w$ at a fixed cut for every prime. Write $T(W)$ and $T(R)$ for the canonical-flow tableaux of the web and its matching ([M+14](#ref-MPT14), §4).

<a name="cor:chain-flag-coefficient"></a>

**Lemma 4D.2.** For any cut of an original chain or binary web with count $\lambda$, the labels $x=w_{T(R)}$ and $w=w_{T(W)}$ avoid $4321$ and satisfy

$$
[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p\mid\lambda}.
$$

<a name="proof-cor:chain-flag-coefficient"></a>

*Proof.*

The generic summands are $R$ and a single unshifted complement by [Lemma 3E.1](#thm:chain-order) and [Lemma 3G.3](#cor:binary-order). The canonical-flow rule gives the complement label $T(W)$ ([M+14](#ref-MPT14), Proposition 5.27 and Theorem 5.31). If $p\mid\lambda$, the modular $W$ is indecomposable with label $T(W)$, since the projective with label $T(R)$ lifts to $R$ alone and the label of $W$ must appear in its own generic decomposition. If $p\nmid\lambda$, the normalized projector splits off $R$ over the valuation ring. The complement is indecomposable over both fields, with no generic copy of $R$. For any cut, the signed weight satisfies the same hypotheses in [Lemma 4B.1](#lem:rectangle-two-rsk) and [Lemma 4C.2](#lem:dynkin). Only the explicit block formula for $x$ in the proof of [Lemma 4D.1](#prop:fixed-parabolic-correction) uses alignment. The restriction, descent and flag refinement there give the coefficient at every cut.

<a name="proof-thm:flags"></a>

*Proof of [Theorem 1C.1](#thm:flags).*

Use an aligned cut of the $2r$-leg web $W(n)$ in [Theorem 1B.1](#thm:integer-pairings). If $r$ is odd, the midpoint lies inside a pair. In that case, reverse all orientations if necessary so that $\nu_r=2$. Each complete pair contributes three to the first-half weight sum, so $D=3r-\sum_{j\le r}\nu_j=\lfloor3r/2\rfloor=O(\log n)$. The two preceding lemmas give the permutations and the coefficient. For $p\mid n$ the integral parity extension at $w$ has decomposable rationalization. If the integral intersection complex had $p$-torsion-free stalks and costalks, rational parity would identify it over $\mathbb Z_p$ with this parity extension. Its rationalization is indecomposable, a contradiction ([Wil14](#ref-Wil14), proof of Theorem 3.7). This proves the torsion claim and completes the proof of [Theorem 1C.1](#thm:flags).

<a name="rem:three-row-threshold"></a>

**Remark 4D.3.** The lower label needs its third row. If $x$ avoids $321$, then $[\underline H_x]\,{}^p\underline H_w=\delta_{x,w}$ for every $w$. Indeed, the Temperley–Lieb quotient kills the ordinary basis elements containing $321$ and sends each remaining $\underline H_y$ to its diagram element $b_y$, the product along any reduced word ([GL99](#ref-GL99), Theorem 3.6), ([GL01](#ref-GL01), Theorem 2.2.3 and Corollary 3.1.2). The images of the $p$-canonical elements have nonnegative diagram coefficients ([JW17](#ref-JW17), Proposition 4.2). For $321$-avoiding $w$ the reduced Bott–Samelson product maps to $b_w$ and contains ${}^p\underline H_w$ once. Otherwise choose a reduced word containing $sts$ and replace the three factors by $\underline H_{sts}$. This smooth rank-two character is the same in every characteristic. The product maps to zero and contains ${}^p\underline H_w$ once by length additivity. Positivity gives the assertion in both cases.

<a name="sub:nilhecke-forms"></a> <a name="section-4E"></a>

### 4E. Two more local forms

A reduced word allows us to see the same integers by nil Hecke calculus. Write $[i,j]$ for the consecutive simple reflections from $s_i$ to $s_j$, in decreasing index order if $i>j$. Label each step in a subexpression by $U$ or $D$ according as the reflection would increase or decrease length, and by $1$ or $0$ according as it is taken or skipped. The resulting string of zeros and ones is the mask. Its defect is $\#U0-\#D0$.

<a name="statement-4E.1"></a>

**Example 4E.1 (Two flowers).** Mark the upper join. At cut $a$ in [Figure 26](#fig:flag-two-cuts) the boundary word reads $221122112211221211$. In $S_{13}$ the pair is

$$
\begin{aligned}
 x&=(1,4,3,2,7,6,5,10,9,8,13,12,11),\\
 w&=(4,6,7,1,10,12,2,13,3,8,9,11,5).
\end{aligned}
$$

Their lengths are $12,30$ and the upper shape is $(6,6,1)$. The orientation count $3$ gives $[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p=3}$. Moving the cut one leg clockwise to $b$ gives the boundary word $211221122112212112$. This cut gives the two-flower entry in the table in [Section 1](#sec:introduction).

<a name="fig:flag-two-cuts"></a>

**Figure 26.** Two cuts of the same web and its matching. Moving clockwise from $a$ to $b$ takes the cut from inside a pair to between pairs. The diagrams below give the shape of $w$ at each cut. Filled boundary points have weight two and open ones weight one. [Drawing](../Hexagonal_webs.pdf#page=23)

Take the reduced word

$$
[5,12]\,[10,11]\,[8,10]\,[7,9]\,[3,8]\,[2,6]\,[1,3].
$$

Enumerate the masks on each half of the word, matching intermediate permutations and opposite defects. Exactly one defect-zero mask ends at $x$. It has no $D1$, and its $U0$ positions are $3,6,9,13,14,18,21,25,28$. Insert $\alpha_i=X_i-X_{i+1}$ at each $U0$ and the divided difference $D_i=(1-s_i)/\alpha_i$ elsewhere ([HW18](#ref-HW18), Theorem 5.1). Write $D_x$ for the divided-difference product along a reduced word for $x$ and $\delta_x$ for the group-basis element of the localized nil Hecke algebra. The $D_i$ belong to the parabolic $S_3^4$, whose longest element is $x$. Thus only $D_x$ contributes to the coefficient of $\delta_x$. In the divided-difference basis the coefficient of $D_x$ is a polynomial over $\mathbb Z$. With $\deg X_i=1$, the mask operator and $D_x$ both have degree $-12$, so this polynomial is an integer. At $X_i=i$ the $\delta_x$ coefficient is $-3/16$ for the mask and $1/16$ for $D_x$. The entire middle form is therefore $(-3)$.

<a name="ex:three-flower-form"></a>

**Example 4E.2 (Three flowers).** Mark both joins below. Take the aligned cut with clockwise boundary word $122121211221122112211221$. Here $x$ reverses six consecutive triples and

$$
w=(6,9,2,12,3,4,5,14,1,18,7,8,15,16,10,17,11,13).
$$

Their lengths are $18,46$ and the upper shape is $(9,7,2)$. Use the reduced word

$$
\begin{aligned}
 &[13,17]\,[11,15]\,[16,15]\,[10,13]\,[14,12]\,[8,11]\\[-2pt]
 &\qquad{}\cdot[7,10]\,[5,1]\,[6,3]\,[2,3]\,[7,5]\,[4,8].
\end{aligned}
$$

Again there is one defect-zero mask at $x$, with no $D1$. Its divided differences are indexed by simple reflections in $S_3^6$, whose longest element is $x$. The mask operator has degree $-18$, so the polynomial coefficient of $D_y$ has degree $\ell(y)-18$. Thus all terms with $y<x$ vanish and the operator is an integer multiple of $D_x$. It sends $\prod_{j=0}^5 X_{3j+1}^2X_{3j+2}$ to $4$, and $D_x$ sends it to $1$. Hence the entire middle form is $(4)$. The mask and the evaluation are checked over $\mathbb Z$ in `pruned_flag_masks.py`.

<a name="statement-4E.3"></a>

**Remark 4E.3.** For an ordinary chain of $n\ge2$ flowers, every cut gives at least $\lceil(n-1)/6\rceil$ boxes in the third row of the upper tableau. To see this, let $c_1\ge c_2\ge c_3$ be the signed column heights after $r=3(n+1)$ legs. The opposite boundary sector has depth $h=c_1-c_3$. The longest and shortest flag rows have lengths $t+h$ and $t$, where $t=r-c_1$, so $D\le3t+2h$. Each boundary sector is at most two dual edges from a flower center and consecutive centers are two edges apart. Thus $h\le2(n+1)$. At most $r/2+1$ of the first $r$ weights are two, giving $D\ge3r/2-1$. Combining the two bounds gives the claim.

<a name="sub:local-form"></a> <a name="section-4F"></a>

### 4F. What the integral local form remembers

Fix a prime $p\mid\lambda$, where $(\lambda)$ is the full pairing of $W$ and $R$, and the aligned labels $x,w$ of [Lemma 4D.1](#prop:fixed-parabolic-correction). Work over $\mathcal O=\mathbb Z_p$ with fraction field $K=\mathbb Q_p$. Write $C_x$ for the Schubert cell in its closure $X_x$. Write $\mathrm{Fl}_D$ for the full flag variety. In $Y=\mathrm{Fl}_D\setminus(X_x\setminus C_x)$ the inclusion $i:C_x\hookrightarrow Y$ is closed. Let $\mathcal E_u(\mathcal O)$ be the indecomposable parity extension for $C_u$. Put $E=\mathcal E_w(\mathcal O)|_Y$ and let $d=\ell(x)$ be the length of $x$. Evaluate cohomology sheaves at a point of $C_x$.

<a name="prop:local-primary-form"></a>

**Lemma 4F.1.** The costalk-to-stalk map

$$
H^{-d}(i^!E)\longrightarrow H^{-d}(i^*E)
$$

has one nonzero Smith invariant, generating $\lambda\mathcal O$. For every $k\ge1$, the invariant $p^k$ occurs in flag size $O(k\log p)$ with both labels avoiding $4321$.

<a name="proof-prop:local-primary-form"></a>

*Proof.*

If $\operatorname{End}^0(A)=\mathcal O$, denote by $I(A,B)$ the ideal generated by degree-zero composites $A\to B\to A$. We follow this ideal from the web to the cell.

*The web.* The lifted modular decomposition of $W$ has a unique summand $M$ containing a generic copy of $R$. All other composites vanish over $K$, hence over $\mathcal O$. Thus $I(R,M)=I(R,W)=\lambda\mathcal O$.

*The two partial flags.* Write $P_x,P_w$ for the corresponding integral Dynkin projectives. The cyclotomic quotient takes these to $R,M$ up to a common shift. Indeed, over the residue field the quotient gives the projective cover of the same surviving simple, by adjunction and the surjection on idempotent endomorphism rings. Projective lifts are unique ([Wil14](#ref-Wil14), §2.3). The two shifts agree because the web copy of $R$ is unshifted and the generic Dynkin multiplicity polynomial is $1$. In either direction, lift the homogeneous matrix entries of a map between $R$ and $M$ in their required degrees, then multiply by the two degree-zero idempotents.

The contravariant Dynkin equivalence ([Wil14](#ref-Wil14), (3.1)), restriction to $U$ and frame-bundle descent give two-flag objects $A,B$ from $P_x,P_w$. Write $Q$ for the cyclotomic quotient with the common grading shift removed, so $Q(P_x)=R$ and $Q(P_w)=M$. Write $F$ for the contravariant functor to the two flags, using descent inverse to $q^*[h]$ for the frame bundle $q$ of relative dimension $h$. Thus $F(P_x)=A$ and $F(P_w)=B$ in the dense-orbit normalization. Work equivariantly over $\mathcal O$ with the constant pariversity. The unshifted generic copy at $x$ shows that the two Dynkin parity complexes are both even or both odd. For the complementary closed inclusion $t$, the obstruction group $\operatorname{Hom}(t^*E_1,t^!E_2[1])$ vanishes ([J+14](#ref-JMW14), Corollary 2.8 and Proposition 2.11). The support of $A$ pulls back to the smooth orbit closure for the parabolic longest element $x$ in the double full flag. Smoothness descends along the flag bundle, so $A$ is the shifted constant sheaf on its support. In particular $\operatorname{End}^0(A)=\mathcal O$ and $\operatorname{End}^{<0}(A)=0$. Let $S$ be the multiplicity-one top summand of $P_x\otimes K$, corresponding to the intersection complex of the Dynkin orbit closure labeled by $x$. It maps to $R_K$ under the quotient by [Lemma 4C.2](#lem:dynkin), and to $A_K$ under restriction and descent. Since $R_K$ and $A_K$ are indecomposable, the other summands map to zero on each side. For $u:P_x\to P_w$ and $v:P_w\to P_x$ of degree zero, the middle vertical arrow takes the $S,S$ matrix entry over $K$. It is $c\,\operatorname{id}_S$ since $\operatorname{End}^0(S)=K$. The outer vertical arrows extend scalars.

$$
\begin{array}{ccccc}
 \operatorname{Hom}^0(R,M)&\twoheadleftarrow&\operatorname{Hom}^0(P_x,P_w)&\twoheadrightarrow&\operatorname{Hom}^0(B,A)\\
 \operatorname{Hom}^0(M,R)&\twoheadleftarrow&\operatorname{Hom}^0(P_w,P_x)&\twoheadrightarrow&\operatorname{Hom}^0(A,B)\\[3pt]
 Q(v)Q(u)&\longleftarrow&vu&\longrightarrow&F(u)F(v)\\
 \big\downarrow &&\big\downarrow &&\big\downarrow\\
 c\,\operatorname{id}_{R_K}&\longleftarrow&c\,\operatorname{id}_S&\longrightarrow&c\,\operatorname{id}_{A_K}.
\end{array}
$$

Both integral composites therefore have the same scalar in $\mathcal O\subset K$. Lifting a pair of maps from either side gives both inclusions, so $I(A,B)=I(R,M)=\lambda\mathcal O$.

*The full flag.* For either refinement $f$, the flag-bundle formula and adjunction express maps between the pullbacks as sums $\sum_h c_h f^*u_h$. Here the tautological classes act naturally, $c_0=1$ and the other $c_h$ have positive degree. A degree-zero map has $\deg u_h=-\deg c_h$. In a composite any term with $\deg c_h+\deg c_j>0$ vanishes by $\operatorname{End}^{<0}(A)=0$. Both refinements therefore preserve the ideal. Fixing the first full flag gives $I(\mathcal E_x(\mathcal O),\mathcal E_w(\mathcal O)) =\lambda\mathcal O$. Restriction to $Y$ surjects on mixed maps by the same parity argument. The lower object there is $i_*\mathcal O[d]$, still with scalar degree-zero endomorphisms.

*The cell.* By adjunction a scalar composite factors through $i^!E\to i^*E$ ([J+14](#ref-JMW14), §3.1 and Remark 3.12). Both complexes split into shifted constants on $C_x$. A nonzero composite through shifts $\mathcal O[d+t]$ in $i^!E$ and $\mathcal O[d+s]$ in $i^*E$ requires $t\ge0$, $s-t\ge0$ and $-s\ge0$, since stabilizer cohomology has nonnegative degrees. Thus $s=t=0$. The matrix in the lemma has entry ideal $\lambda\mathcal O$. Over $K$ the unshifted intersection complex of $X_x$ contributes an identity block of rank one. Any other nonzero middle block would split off another copy on $Y$ by adjunction, contrary to the generic decomposition. Parity makes both modules free, so the entry ideal gives its sole nonzero Smith invariant. Taking $\lambda=p^k$ in [Theorem 1B.1](#thm:integer-pairings) and using the aligned labels gives the size and row bounds.

<a name="cor:integral-local-intersection"></a>

**Lemma 4F.2.** For the aligned binary labels $x<w$ of [Theorem 1C.1](#thm:flags), the integral middle local intersection form at $C_x$ has a direct summand $\mathbb Z/n\mathbb Z$ in its cokernel for every reduced expression of $w$.

<a name="proof-cor:integral-local-intersection"></a>

*Proof.*

For $p\mid n$ the shifted Bott–Samelson pushforward over $\mathbb Z_p$ is parity. The resolution is an isomorphism over $C_w$, so its restriction there is $\mathbb Z_p[\ell(w)]$. This gives exactly one unshifted copy of $\mathcal E_w(\mathbb Z_p)$ ([J+14](#ref-JMW14), Theorem 4.6 and Proposition 4.11). The local form respects the splitting, so its cokernel has a summand of order $p^{v_p(n)}$ by [Lemma 4F.1](#prop:local-primary-form). The labels and reduced word are fixed as $p$ varies. Flat extension of the integral local cochains gives the same matrix over $\mathbb Z_p$. The resulting cyclic summands in the primary parts of the integral cokernel together give $\mathbb Z/n\mathbb Z$.

<a name="statement-4F.3"></a>

**Remark 4F.3.** For $j:Y\setminus C_x\hookrightarrow Y$, the same invariant gives the torsion subgroup $\mathcal O/\lambda\mathcal O$ of $H^{-d}(i^*Rj_*j^*E)$. This follows from the triangle with $i^!E$ and $i^*E$, since $H^{-d+1}(i^!E)=0$. Here the coefficient complex on the punctured neighborhood is the parity extension. The cyclic summand $\mathbb Z/n\mathbb Z$ in [Lemma 4F.2](#cor:integral-local-intersection) belongs to the Bott–Samelson cokernel. For the ordinary integral intersection complex on $X_w$, [Theorem 1C.1](#thm:flags) detects $p$-torsion in a stalk or costalk for each $p\mid n$. Its torsion exponents remain open.

<a name="sub:layered"></a> <a name="section-4G"></a>

### 4G. One Schubert variety for many primes

In $S_{3k}$, let $b_k$ list the increasing triples $(3k-2,3k-1,3k),\ldots,(1,2,3)$ in decreasing block order. Put $Y_k=X_{b_k}$. The first panel in [Figure 27](#fig:layered) shows $b_5$. The construction below fits both examples in $Y_5$ using aligned cuts. Keeping its first six entries leaves room for the one-flower stratum in $S_9$. Keeping its first two leaves room for the two-flower stratum in $S_{13}$, using cut $b$ in [Figure 26](#fig:flag-two-cuts). Their multiplicities in the reduction of the same integral intersection complex detect $2$ and $3$, respectively.

<a name="fig:layered"></a>

**Figure 27.** Two strata in $Y_5$. The shaded prefix agrees with $b_5$. The web prescribes the relative order of the remaining dots. In each panel, column $i$ records the value in position $i$, counted from below. [Drawing](../Hexagonal_webs.pdf#page=25)

Write $\mathrm{IC}_A(u)$ for the perverse middle intersection complex of $X_u$ over $A$, and use brackets for composition multiplicities in the perverse category.

<a name="thm:layered"></a>

**Lemma 4G.1.** For $k\ge8$ and $2\le n\le 2^{\lfloor k/4\rfloor}+1$ there is an explicit $z_{n,k}<b_k$ such that, for every prime $p$,

$$
[\mathbb F_p\otimes_{\mathbb Z}^{L}\mathrm{IC}_{\mathbb Z}(b_k):
                \mathrm{IC}_{\mathbb F_p}(z_{n,k})]=\mathbf{1}_{p\mid n}.
$$

<a name="proof-thm:layered"></a>

*Proof.*

Write $d(t)=t^{-1}w_0$, where $w_0$ is the longest permutation in the symmetric group containing $t$. Evaluation at $1$ forgets the grading shifts. Achar and Riche’s decomposition formula gives

$$
[\mathbb F_p\otimes_{\mathbb Z}^{L}\mathrm{IC}_{\mathbb Z}(d(u)):
             \mathrm{IC}_{\mathbb F_p}(d(v))]
       = \bigl([\underline H_u]\,{}^p\underline H_v\bigr)(1).
$$

Indeed, their parity entry $(a,b)$ sums shifts for $a^{-1},b^{-1}$ and equals the projective entry $(aw_0,bw_0)$. The projective matrix is the transpose of the intersection-complex matrix ([AR16](#ref-AR16), §2.7 and Theorem 2.6). All primes are good for $\mathrm{GL}_D$ and flat extension to $\mathbb Z_p$ commutes with middle extension.

Take the aligned binary pair $x<w$ in $S_D$ from [Theorem 1C.1](#thm:flags), with $D=\lfloor3r/2\rfloor$. The formula and [Lemma 4D.2](#cor:chain-flag-coefficient) give the required multiplicity in $X_{d(x)}$. For $n\ge4$, if $\ell$ is the bit length of $n-2$, then $2r\le16\ell-2$ and $\ell\le\lfloor k/4\rfloor$. Hence $D\le12\ell-2\le3k$. For $n=2,3$ the aligned cuts give $D=9,13$, respectively, so these two examples fit already at $k=5$.

It remains to fit this pair in $Y_k$. The last $D$ entries of $b_k$ have relative order $d(x)=xw_0$, since the aligned lower label $x$ is an involution. This relative order consists of an increasing block of size $D\bmod3$ followed by increasing triples in descending block order. Keep the first $3k-D$ entries of $b_k$ and put its remaining values in relative order $d(w)$. This is $z_{n,k}$.

Project to the partial flag of the first $3k-D$ steps. The common prefix determines a cell $C$ open in the image of $Y_k$. Unipotent echelon representatives transport the fiber over the coordinate flag to each point of $C$. At that flag the unused coordinate indices identify the dense fiber cell with $C_{d(x)}$. Taking its closure in the fiber gives the stratified product $C\times X_{d(x)}$ over $C$. The cell of $z_{n,k}$ corresponds to $C\times C_{d(w)}$. Thus the restriction of $\mathrm{IC}_{\mathbb Z}(b_k)$ is the pullback from $X_{d(x)}$, shifted by $\dim C$. Exact restriction preserves the multiplicities of the surviving simple strata.

<a name="cor:many-constituents"></a>

**Lemma 4G.2.** Let $k\ge8$ and $M=2^{\lfloor k/4\rfloor}+1$. For each prime $p\le M$, the reduction of $\mathrm{IC}_{\mathbb Z}(b_k)$ has at least $\lfloor M/p\rfloor/10$ distinct multiplicity-one constituents. The characteristic cycle of the ordinary complex intersection cohomology $D$-module of $Y_k$ has at least $c\,2^{k/4}$ distinct irreducible components, for an absolute $c>0$.

<a name="proof-cor:many-constituents"></a>

*Proof.*

Integers with distinct sets of prime divisors give distinct strata by [Lemma 4G.1](#thm:layered). Take $n=pt$, with $t\le L=\lfloor M/p\rfloor$ squarefree and prime to $p$. Discard multiples of $p$ and of prime squares $q^2$ for $q\ne p$. There remain at least

$$
L\big(1-\frac1p-\sum_{q\ne p}q^{-2}\big)
 \ \ge\ L\big(\frac34-\sum_{j=2}^{\infty}j^{-2}\big)>L/10
$$

choices, since $(p-1)/p^2\le1/4$. Their prime divisor sets are distinct. For $p=2$, the corresponding conormal closures occur in the characteristic cycle with at least the modular decomposition multiplicity ([VW13](#ref-VW13), Theorem 2.1).

<a name="statement-4G.3"></a>

**Remark 4G.3.** The $t$-fold Kashiwara–Saito product also has at least $2^t$ conormal components ([KS97](#ref-KS97), [VW13](#ref-VW13)). Here the stratum in $Y_k$ records all prime divisors of $n$. The choice of triples matters: if $U$ has no increasing subsequence of length three, $x=w_0U^{-1}$ avoids $321$. By [Remark 4D.3](#rem:three-row-threshold) and the decomposition formula,

$$
[\mathbb F_p\otimes_{\mathbb Z}^{L}\mathrm{IC}_{\mathbb Z}(U):\mathrm{IC}_{\mathbb F_p}(V)]
       =\delta_{U,V}.
$$

In particular reversing the order of increasing pairs gives simple reduction at every prime.

<a name="sub:lusztig-james"></a> <a name="section-4H"></a>

### 4H. Lusztig's and James's conjectures

The web gives three-row permutations with a specified coefficient. For comparison with torsion explosion, take an ordinary chain of $n$ flowers, with $r=3(n+1)$. For $n\ge3$, write the end vectors in [(3B.1)](#eq:transfer) as rows or columns of $U^2$ or $D^2$. The count is then a matrix entry of a word of length $n+1$ in $U,D$. For $n=1,2$ take the upper-right entry of $U^2,U^3$, respectively. Williamson realizes these entries up to sign as rank-one Bott–Samelson forms in flag size $3n+8$ ([Wil17](#ref-Wil17), §6.2). Together with congruence expansion this gives a Bott–Samelson cokernel with a summand $\mathbb Z/h\mathbb Z$ in flag size $O(\log h)$ for every $h\ge2$. Indeed, the scalar $\lambda$ in [Lemma 3F.3](#cor:log-prime) satisfies $v_p(\lambda)=v_p(h)$ at each $p\mid h$, so $\mathbb Z/h\mathbb Z$ splits off $\mathbb Z/\lambda\mathbb Z$. For $h=p$ prime, ([BT26](#ref-BT26)) gives $p$-torsion in flag size $O(\log p)$.

<a name="statement-4H.1"></a>

**Example 4H.1.** For the prime $F_{47}=2\,971\,215\,073$, the $45$ flowers give flag size $207$. Williamson’s size is $143$. For the equioriented comparison, forking gives $414$ positive legs. The dimension-vector entries $3\min(i,138)-i$ for $1\le i<414$ sum to flag size $57\,132$ ([LM98](#ref-LM98)). Two smaller aligned cuts illustrate the binary construction:

$$
\begin{array}{c|c|cc|c|c}
 n&D&\ell(x)&\ell(w)&\text{upper shape}&
       \text{primes with }[\underline H_x]\,{}^p\underline H_w=1\\ \hline
 6&25&24&82&(12,8,5)&2,3\\
 13&42&42&172&(18,14,10)&13
 \end{array}
$$

For $6$, the doubled rail in [Figure 4](#fig:intro-six) changes $(2,1)$ to $(4,1)$ and closing gives $4+2=6$. From the marked cut the first two legs have weights $1,2$. The depths go $0,1,0$ in the matching and $0,1,2$ in the web. The rule of [Example 4A.1](#ex:flag-braden) puts $1$ in column one of both tableaux and $2$ in columns two and three for the matching, one and two for the web. Reading the remaining legs the same way and applying [Lemma 4B.1](#lem:rectangle-two-rsk) gives the two permutations in [Example 1C.4](#ex:intro-six). The second row uses the $56$ legs of [Figure 22](#fig:binary). Both cuts are specified in `binary_flags.py`.

<a name="proof-cor:james"></a>

*Proof of [Theorem 1D.1](#cor:james).*

Since ${}^p\underline H_w\ne\underline H_w$, Williamson’s criterion gives the failure of Lusztig’s conjectured bound for $p>D$ ([Wil17](#ref-Wil17), Proposition 7.2). For James assume $p>\binom D2$ and put

$$
\rho_D=(D-1,\ldots,0),\qquad
 \sigma=(p-1)\rho_D,\qquad \eta_t=(\sigma+t w_0\rho_D)'
 \quad(t=x,w),
$$

where prime denotes conjugation of partitions. Write $h_{x,w}(v)$ and ${}^ph_{x,w}(v)$ for the coefficients of the standard basis element $H_x$ in $\underline H_w$ and ${}^p\underline H_w$, respectively. In the $p$-restricted convention, Ringel duality and the Schur functor identify the decomposition numbers for the Schur images of the costandard $\eta_x$ and the simple $\eta_w$ with the standard Hecke coordinates $h_{x,w}(1)$ and ${}^ph_{x,w}(1)$ ([Wil17](#ref-Wil17), §8). The extra summand at $x$ contributes $h_{x,x}(1)=1$ and the remaining contributions are nonnegative. The beta numbers $p(D-i)+t^{-1}(i)-1$ for $\eta_t'$ slide to $0,\ldots,D-1$. Thus the partitions have empty $p$-core and block weight $\binom D2$.

For $n=p$ with $p-2$ of bit length $\ell$, we have $D\le12\ell-2$. At $\ell=15$ already $2^{14}>\binom{178}{2}$. Each successive doubling of $2^{\ell-1}$ exceeds the growth factor of $\binom{12\ell-2}{2}$. The case $\ell=14$ also gives the inequality for $p\ge2^{14}$, completing the proof of [Theorem 1D.1](#cor:james).

<a name="statement-4H.2"></a>

**Example 4H.2.** The $45$-flower prime satisfies $\binom{207}{2}=21\,321<F_{47}$. For a smaller James example take $17$ flowers with marks `TBTBTBTTBTTBTBTB`. The row before the final bottom rung is $(773,1263)$, giving the prime $3299$. Now $D=81$ and $\binom{81}{2}=3240<3299$, so the example lies in $S_{10\,688\,760}$. At the first aligned cut the lengths are $81,283$ and the upper shape is $(45,26,10)$. The program `james_partitions.py` prints the two partitions as distinct parts with multiplicities.

<a name="statement-4H.3"></a>

**Example 4H.3.** Speyer’s characteristic-$7$ counterexample to James’s conjecture for the Hecke algebra of $S_{24}$ at a primitive fourth root of unity comes from a Specht-module Gram matrix ([Spe26](#ref-Spe26), Theorem 1.1 and §3).

After deleting its six zero rows and columns, Speyer’s Gram matrix is integrally congruent to the negative Cartan matrix of type $A_{13}$. Take the fourteen fitting orientations of the all-top chain of thirteen flowers as an orthonormal basis. Their sum has squared norm $14$, the absolute value of the foam pairing, and its orthogonal complement is the $A_{13}$ root lattice. See [Figure 28](#fig:speyer-flower-lattice).

<a name="fig:speyer-flower-lattice"></a>

**Figure 28.** The contracted red graph of the all-top chain of thirteen flowers. The downward route $i$ determines a directed cycle, shown in blue for $i=6$. Leaving the arrows as drawn or reversing one cycle gives the fourteen fitting orientations. [Drawing](../Hexagonal_webs.pdf#page=27)

<a name="sec:better"></a> <a name="section-4I"></a>

### 4I. Optimal torsion explosion and some proliferation via flowers

So far we have grown flowers along a chain. We can also branch, or add whole layers of hexagons and fill a patch of the plane. [Figure 29](#fig:where-flowers-grow) shows what this buys us. A strip can be made entirely of hexagons and have no complete flowers. A honeycomb disk of radius $L$ has $1+3L(L+1)$ bounded faces and $6(L+1)$ boundary legs. Spacing the centers a fixed distance apart gives $\Theta(L^2)$ disjoint flowers.

<a name="fig:where-flowers-grow"></a>

**Figure 29.** Each cell depicts a bounded face. The strip has no complete flower. The patch has three disjoint flowers, outlined in red. [Drawing](../Hexagonal_webs.pdf#page=27)

The same geometry occurs more generally. For a connected non-elliptic web with $b$ legs, Euler’s formula and trivalence give

$$
d_\infty+\sum_{f\text{ bounded}}(d(f)-6)=4b-6,
$$

as in [Lemma 3F.4](#prop:size). Here $d(f)$ is the number of sides of $f$ and $d_\infty$ is the length of the outer face walk. Each nonhexagon has at least eight sides, so their total perimeter and $d_\infty$ are both $O(b)$. Thus only $O(b)$ faces are nonhexagons or touch a nonhexagon or the boundary. With $\Theta(b^2)$ bounded faces, the remaining faces contain $\Theta(b^2)$ disjoint flowers.

The first gain is in the size of the pairing for a given boundary. In [Figure 30](#fig:torsion-explosion-optimization), both arrangements have seven cells and give webs with $48$ legs. The chain reaches $34$ and the branched patch gives $41$ by [Lemma 3G.2](#lem:polygon-closure).

<a name="fig:torsion-explosion-optimization"></a>

**Figure 30.** Two marked dissections with the same boundary cost. On the right, the two states of the shaded middle cell give $25$ and $16$ fitting orientations. [Drawing](../Hexagonal_webs.pdf#page=28)

How far can the boundary savings go? Williamson attains primes exponential in the flag size ([Wil17](#ref-Wil17), §6.2 and Appendix A). An odd prime dividing an exact red graph scalar is at most $2^{b-2}$ by [Lemma 3F.4](#prop:size). This leaves room to improve the constant within the scalar construction. The disk suggests a different scale: its disjoint flowers already give a foam composite of size $2^{\Theta(L^2)}$, entirely from factors of two. Could overlapping reductions through the same lower label give a nonzero Smith invariant of the full integral pairing with a prime divisor $p\ge\exp(cL^2)$ for some $c>0$ and arbitrarily large $L$? If such a rank drop transferred to flags of size $O(L)$, it would give flag size $O(\sqrt{\log p})$ along those primes, improving the order attained by Williamson’s examples. Such examples would give, along the same primes, counterexamples to Lusztig’s bound for $\operatorname{SL}_D$ with $D=O(\sqrt{\log p})$ and to James’s conjecture in $S_{k}$ on $k=O(p\log p)$ letters, by the argument in [Section 4H](#sub:lusztig-james).

<a name="L:Optimal"></a>

**Lemma 4I.1.** The square-root-log scale would be optimal in order for almost all primes.

<a name="proof-L:Optimal"></a>

*Proof sketch.*

One reduced word per permutation in $S_d$ gives at most $(d!)^2$ graded local forms. Their ranks in all shifts detect the torsion primes ([JW17](#ref-JW17), §3, Lemma 3.4). Their dimensions are at most $2^{d(d-1)/2}$. At $X_i=i$, all roots have absolute value between $1$ and $d-1$. Each localized generator acts on at most three strands, so its matrix has row sums of absolute values bounded by $d^{O(1)}$. A light leaf uses $O(d^2)$ steps, for each of which we may choose $O(d^4)$ braid moves by ([AD10](#ref-AD10)). For two leaves of opposite degrees, multiplying the row norms bounds the integral entry on the top subexpression by $d^{O(d^6)}$. Every rank-dropping prime divides a chosen nonzero minor of maximal rank. Hadamard’s inequality and summing over $d\le D$ give at most $2^{D(D-1)/2+O(D\log D)}$ torsion primes through flag size $D$. For $D=\lfloor c\sqrt{\log X}\rfloor$ with $c>0$ small, this is $o(X/\log X)$. Hence for a density-one set of primes $p$, Schubert $p$-torsion requires flag size at least $c\sqrt{\log p}$.

In another direction, for a fixed prime $p$, ([BT26](#ref-BT26)) show that the proportion of Schubert varieties carrying $p$-torsion tends to one. That paper starts with a torsion example in flag size $m=O(\log p)$. In type $A$, the block argument therein bounds the exceptional proportion in $S_D$ by $(1-1/m!)^{\lfloor D/m\rfloor}$. A smaller planar example would improve that estimate. So would finding $s$ distinct upper labels carrying $p$-torsion at the same size $m$, since each block would then have $s$ chances to match and $1/m!$ would become $s/m!$.

Packing a disk suggests looking within one Schubert variety as well. Can these flowers give $2^{cL^2}$ cyclic $2$-primary summands in one degree of an integral intersection cohomology stalk or costalk at flag size $O(L)$? The next step is to see which contributions survive in the full integral pairings and then in intersection cohomology. We leave the planar questions open.

<a name="sec:honeycomb"></a> <a name="section-5"></a>

## 5. From flowers to large change-of-basis coefficients

Next up, the honeycomb.

<a name="section-5A"></a>

### 5A. One projector for each subset

Index the hexagons by axial coordinates $(u,v)$. The disk $H_L$ consists of those with $\max(|u|,|v|,|u+v|)\le L$. Attach a leg at each bivalent perimeter vertex and orient the web bipartitely. Cf. [Figure 31](#fig:packing).

<a name="fig:packing"></a>

**Figure 31.** Seven disjoint flowers. Reducing the seven dashed rings gives scalar $\pm 2^7$. Keeping the individual rings gives $2^7$ orthogonal projectors. [Drawing](../Hexagonal_webs.pdf#page=29)

Each new layer adds six legs, so $H_L$ has $b=6(L+1)$ legs and $O(L^2)$ vertices. Take the flowers centered in $4\mathbb Z^2$ with $\max(|u|,|v|,|u+v|)\le L-2$. Their disks are disjoint and their number is $k=\Theta(L^2)$.

In disk $j$, write $p_j$ for the reduction foam to the six arcs and $i_j$ for its reflection, as in [Figure 1](#fig:flower). Then $E_j=i_jp_j/(\pm2)$ projects onto the matching. Extend it by the identity outside the disk. The disks are disjoint, so the $E_j$ commute. For $I\subseteq\{1,\ldots,k\}$ put

$$
Q_I=\prod_{j\in I}E_j\prod_{j\notin I}(1-E_j).
$$

These projectors are orthogonal and sum to one. We need all of them to survive.

<a name="lem:packing-projectors"></a>

**Lemma 5A.1.** Every $Q_I$ is nonzero over $\mathbb C$.

<a name="proof-lem:packing-projectors"></a>

*Proof.*

Deform the dot relation to $X^3=c$ over $\mathbb C[c]$, with $\deg c=6$ and $X$ denoting the dot operator. Circle, digon and square decompositions give finite graded-free Hom spaces ([MV07](#ref-MV07), Lemma 2.9). For six disjoint arcs, the circle decomposition puts the identity in degree zero and all other basis elements in positive degrees. Since $c$ has positive degree, the relation $p_ji_j=\pm2\,\operatorname{id}$ at $c=0$ holds throughout the deformation.

At $c=1$ the three roots of $X^3=1$ give three edge colors. For fixed boundary colors the matrix algebra of endomorphisms has a basis of matrix units indexed by pairs of compatible web colorings ([M+14](#ref-MPT14), Theorem 3.10 and Proposition 3.13). Give the full honeycomb its periodic three-coloring of faces, with adjacent faces colored differently. Give each edge the missing color, including the edges cut by the outer boundary. Fix this coloring outside the flower disks. The projector onto colorings with this exterior commutes with the $E_j$ because their foams are vertical there.

Write $d_j$ for the number of extensions across disk $j$. The switch in [Figure 32](#fig:colorings) gives $d_j\ge2$ (the pictured boundary has $21$ extensions).

<a name="fig:colorings"></a>

**Figure 32.** The two colors around the central hexagon can be interchanged with the exterior fixed. Each arc in the reduction joins two ends of the same color. [Drawing](../Hexagonal_webs.pdf#page=30)

On every disk, up to cyclic rotation and permuting the colors, the twelve ends read $(\alpha,\alpha,\beta,\beta)^3$. The matching joins successive pairs, so its six arcs have the unique coloring $(\alpha,\beta)^3$. For a subset $J$ of the disks, let $V_J$ be the complex vector space on colorings of the web reduced at $J$ with our fixed exterior. Each unreduced disk $j$ still has $d_j$ independent choices, so $\dim V_J=\prod_{j\notin J}d_j$. The reduction $p_J$ and its normalized reflection $i_J$ preserve the exterior colors. On these spaces they give

$$
V_\varnothing \xrightarrow{\ p_J\ } V_J
 \xrightarrow{\ i_J\ } V_\varnothing,\qquad
 p_Ji_J=\operatorname{id}_{V_J},\qquad i_Jp_J=\prod_{j\in J}E_j .
$$

The first identity follows by cancelling the signed factor of two at each reduced disk. Thus the rank of the product is $\dim V_J$ (cf. ([MV07](#ref-MV07), §3)). Inclusion-exclusion gives

$$
\operatorname{rank}(Q_I)=\prod_{j\notin I}(d_j-1)=20^{k-|I|}>0
$$

on the same exterior. If $Q_I$ vanished at $c=0$, idempotence would put it in $c^r\operatorname{End}(H_L)$ for every $r$. Graded freeness rules this out. In the ordinary fiber the normalized foams lie in the finite free degree-zero endomorphism algebra over $\mathbb Z[1/2]$. This algebra embeds into its scalar extension to every characteristic-zero field, so nonvanishing over $\mathbb C$ gives nonvanishing over each such field.

<a name="proof-thm:honeycomb"></a>

*Proof of [Theorem 1E.1](#thm:honeycomb).*

The $2^k$ nonzero projectors give at least $2^k$ indecomposable summands, counted with multiplicity. How many different shifted types can occur? Up to shift, the indecomposables are indexed by dual canonical vectors ([M+14](#ref-MPT14), Theorem 5.31), with at most $3^b$ labels. The web projective shifted down by the leg count, $P_{H_L}\{-b\}$, is self-dual ([M+14](#ref-MPT14), Lemma 5.30). Taking self-dual representatives of the indecomposables, a summand at shift $s$ also occurs at shift $-s$. These copies give an endomorphism of degree $2|s|$. The closure of the double has bracket degree $O(L^2)$ by circle, digon and square reduction. Hence only $O(L^2)$ shifts can occur.

Some shifted indecomposable has multiplicity at least $2^k/(O(L^2)3^b)=2^{\Omega(L^2)}$. Its multiplicity is the coefficient of the corresponding power of $v$ in the web-to-dual-canonical expansion. Forking each negative leg changes $b$ to $9(L+1)$ and adds $O(L)$ vertices. The exterior coloring extends over the forks and all the local projectors still commute, so the same count proves the all-positive case of [Theorem 1E.1](#thm:honeycomb).

<a name="section-5B"></a>

### 5B. The sharp exponent

Let $M(b)$ be the largest coefficient of a single power of $v$ in the dual canonical expansion of a non-elliptic planar web with at most $b$ legs.

<a name="cor:optimal-web"></a>

**Lemma 5B.1.** In characteristic zero, $M(b)=2^{\Theta(b^2)}$, also for all-positive boundaries. All the $Q_I$ remain nonzero in odd characteristic.

<a name="proof-cor:optimal-web"></a>

*Proof.*

For the lower bound take the largest honeycomb within the leg budget. For the upper bound draw the dual diskoid as in [Figure 33](#fig:honeycomb-dual). Each trivalent web vertex gives a triangle. Each internal face gives a vertex of degree at least six by non-ellipticity ([F+13](#ref-FKK13), §3.3 of the preprint).

<a name="fig:honeycomb-dual"></a>

**Figure 33.** The seven-hexagon web $H_1$ and its dual diskoid. The shaded triangle joins the centers of the three faces at one web vertex. The central hexagon gives the marked vertex of degree six. Each of the twelve legs meets one boundary edge. [Drawing](../Hexagonal_webs.pdf#page=30)

Split the diskoid at boundary cut vertices and discard edges in no triangle. The disk pieces have total perimeter at most $b$. For a piece of perimeter $l$, the number $V$ of vertices is at most $\lfloor(l+3)^2/12\rfloor$ by ([A+18](#ref-ABH16), Theorem 2). Euler’s formula gives $2V-l-2=O(l^2)$ triangles. Even counting circles from boundary arcs, the double therefore has $O(b^2)$ edges.

At $v=1$ there are at most three color choices per edge and the local tensor entries have absolute value at most one. By [Lemma 2B.1](#lem:mixed-hom), the total endomorphism dimension is at most $3^{O(b^2)}$. Multiplicity $d$ at one shift contributes $d^2$ matrix units in degree zero. This gives the claimed upper bound.

Finally $Q_I$ is defined over $\mathbb Z[1/2]$. If it vanished modulo an odd prime $p$, idempotence would put it in every $p^r\operatorname{End}(H_L)$, contradicting freeness and [Lemma 5A.1](#lem:packing-projectors).

<a name="sec:finite"></a> <a name="section-6"></a>

## 6. From flowers to large mu-coefficients

Next, the finite $\mu$-coefficients. In this section $v$ is the web grading variable, and $q$ is the variable in the ordinary KL polynomials.

<a name="section-6A"></a>

### 6A. A strip with a flower at its end

Start with the flower of ([G+26c](#ref-G26b), §9B). Fork the negative legs and insert the repeated block at the three-strand cut, keeping the flower as in [Figure 34](#fig:strip).

<a name="fig:strip"></a>

**Figure 34.** The strips for $k=0,1$. The pink hexagons are the flower centers. One middle block adds a flower and a connector (ochre). The small $1$ marks the first leg. Read the boundary word counterclockwise from this leg. [Drawing](../Hexagonal_webs.pdf#page=31)

The strip has leading tensor word $c_k=SM^kE$, where

$$
S=\mathtt{AABABBAACACC},\qquad M=\mathtt{BBBAACACC},\qquad
 E=\mathtt{BBCBCC}.
$$

The web block for $S$ contains five complete hexagons. Each $M$ contains six, and each join completes two more. In $S$ and each $M$, a central hexagon has four neighbors in the block and two at the outgoing join. The sixth face internal to $M$ is the connector. This accounts for $k+1$ flowers and $k$ connectors. Indeed Euler’s formula with $25k+30$ trivalent vertices and $9k+18$ boundary vertices gives precisely $8k+7$ bounded faces. The six-cycles and their attachments can be read from `check_strip_faces.py`.

Recall that for $x<y$ of odd length gap $d=\ell(y)-\ell(x)$, we write $\mu(x,y)=[q^{(d-1)/2}]P_{x,y}(q)$. Set $\mu(x,y)=0$ in all other cases.

A word is balanced if the three letters occur equally often and dominant if each prefix has $\#\mathrm{A}\ge\#\mathrm{B}\ge\#\mathrm{C}$. A dominant word of content $(N,N,N)$ records the rows of a standard tableau. For any word of this content, $\pi$ lists the positions of the $\mathrm{C}$’s, then the $\mathrm{B}$’s, then the $\mathrm{A}$’s, increasingly within each block. These permutations are the minimum-length representatives of the cosets $x(S_N\times S_N\times S_N)$ in $S_{3N}$. Put $y_k=\pi(c_k)$ and $\omega=(\mathrm{ABC})^4$. We compare two lower words, which differ only at the last six letters. Namely,

$$
a_k=\omega(\mathrm{ABC})^{3k}\mathrm{ABCABC},\qquad
 a'_k=\omega(\mathrm{ABC})^{3k}\mathrm{AABBCC}.
$$

<a name="sub:strip-transfer"></a> <a name="section-6B"></a>

### 6B. Reading the two coefficients

At the three-strand cut, the transfer uses the $27$ tensor words of length three and one scalar state, denoted by $*$. For the readout in [Figure 35](#fig:strip-states), the degree-one calculation uses just $(\mathrm{ABC},*)$ in that order.

<a name="fig:strip-states"></a>

**Figure 35.** Start at $*$ and follow one curved arrow for each middle block read as $(\mathrm{ABC})^3$. Multiply its weights. The downward arrow gives the terminal word carrying this coefficient in degree one. [Drawing](../Hexagonal_webs.pdf#page=32)

<a name="proof-thm:strip"></a>

*Proof of [Theorem 1E.2](#thm:strip).*

We first correct the raw web to the dual canonical vector $b_{c_k}$. We keep the middle-block transfer matrix $T$, the tail column $\rho$ and the change of cut basis $G$ from ([G+26c](#ref-G26b), §§6–8). In the new basis, the product is $(pG^{-1})(GTG^{-1})^k(G\rho)$, with $p$ the prefix row. Let $\tau$ be the tripod and $\eta$ its merge, with $\tau^4$ denoting four side-by-side tripods. The new prefix is $p=(P,-\tau^4)$, where $P$ is the web in [Figure 36](#fig:finite-prefix-web). Its string of operators is

$$
Y_1Y_2H_2H_1Y_0Y_4H_3Y_2Y_4H_3H_2Y_1Y_3H_2H_1Y_0 .
$$

Here $Y$ is a split and $H$ is the elementary H-web of ([G+26c](#ref-G26b), §3C). Read right to left, numbering positions from zero.

<a name="fig:finite-prefix-web"></a>

**Figure 36.** The prefix $P$ has three inputs below and twelve outputs above. For input $\mathrm{AAA}$ the labels above give its unique degree-zero output $S$. Four petals already meet the central hexagon. The join adds the other two. [Drawing](../Hexagonal_webs.pdf#page=32)

In the new basis the prefix is

$$
pG^{-1}=\big((P-v\tau^4\eta)\Delta^{-1},\ \tau^4\big).
$$

Only the columns $\mathrm{ABC},\mathrm{ACB},\mathrm{BAC}$ of $P$ have negative degrees. The sole term below degree $-1$ is $v^{-2}\omega$ in the $\mathrm{ABC}$ column. The subtraction cancels it. The diagonal map $\Delta^{-1}$ multiplies these three columns by $v$ and fixes the others, so the prefix has polynomial entries. At input $\mathrm{AAA}$ its only constant output is $S$, with coefficient one (see [Appendix A](#app:prefix)). The corrected middle and tail have polynomial entries, and their constant terms extend the leading prefix $S$ to $SM^kE$ ([G+26c](#ref-G26b), §§6–8). Thus the product has $c_k$ with coefficient one modulo $v$ and every other coordinate in $v\mathbb Z[v]$. The product is bar-invariant, so it is $b_{c_k}$.

We now keep the exterior word $\omega$ at the prefix. On the six permutations of $\mathrm{ABC}$ in lexicographic order, the row of $P$ is

$$
(v^{-2}+5+3v^2,\ v^{-1}+4v+v^3,\ v^{-1}+4v+v^3,\ 1+v^2,\ 1+v^2,\ v).
$$

After correction the only constant entry is $1$ in the scalar state $*$. A middle block read as $(\mathrm{ABC})^3$ uses just the two states $(\mathrm{ABC},*)$, with constant transfer $K=\begin{pmatrix}0&1\\2&0\end{pmatrix}$. Both terminal words have zero constant column. Their linear columns are $(1,0)^{\mathsf T}$ for $\mathrm{ABCABC}$ and $(0,1)^{\mathsf T}$ for $\mathrm{AABBCC}$. For the second, apply the $Y$-tables to $\mathrm{ABC}$ in the tail $v^2\tau^2+vW_{\mathrm{AABBCC}}$, where $W_{\mathrm{AABBCC}}$ is the tail web with leading tensor word $\mathrm{AABBCC}$ ([G+26c](#ref-G26b), §§6–8). Thus the two linear coefficients are the entries of $(0,1)K^k$, as in [Figure 35](#fig:strip-states). Since $K^2=2I$, this gives the two cases.

It remains to identify the linear coefficients with ordinary $\mu$. The length gaps are $17k+24$ and $17k+21$. For a word $a$ of content $(N,N,N)$ we have $\ell(\pi(a))=3N^2-\operatorname{inv}(a)$, counting inversions in the order $\mathrm{A}<\mathrm{B}<\mathrm{C}$. Here $\operatorname{inv}(c_k)=21+46k+27\binom{k}{2}$ and $\operatorname{inv}(a_k)=3\binom{6+3k}{2}$. Changing the tail removes three inversions. Write $x=\pi(a)$, $y=\pi(c_k)$ and $d=\ell(y)-\ell(x)$. With FKK’s quantum parameter $z=-v^{-1}$, the coefficient of the tensor word $a$ in $b_{c_k}$ is $v^dP^{J,+}_{x,y}(v^{-2})$, where $P^{J,+}$ is the alternating parabolic KL polynomial for $W_J=S_N^3$ ([F+98](#ref-FKK98), Theorem $2.5'$), ([G+26c](#ref-G26b), (4A.3)). For an odd gap $d$, the other terms in Deodhar’s alternating formula ([F+98](#ref-FKK98), Theorem 1.3(2), equation (1.6)) have the form $\pm P_{xu,y}$, with $u\ne e$ in the parabolic. Minimality gives $\ell(xu)=\ell(x)+\ell(u)$, and $xu\ne y$ since the cosets differ. Thus any such term has degree strictly below $(d-1)/2$. Only $P_{x,y}$ contributes to the top allowed degree. For an even gap the linear term vanishes by parity. This completes the proof of [Theorem 1E.2](#thm:strip).

<a name="rem:strip"></a>

**Remark 6B.1.** The same number occurs before correcting the web. Number its flowers $0,\ldots,k$. Neighboring rings have one dual edge between them. Select the rings $k,k-2,\ldots$ of positive index. These are disjoint and nonadjacent, with a unique pairing and two orientations per cycle. Their exact red graph gives $\pm2^{\lceil k/2\rceil}$ by [(2C.4)](#eq:robert). A direct identification with the tensor coefficient is open.

For $k=0$ the raw coordinate at $a_0$ is $1+7v^2+11v^4+2v^6$. The matching summand supplies its constant term (see [Lemma 2A.1](#thm:flower-pairing)). The other terminal word $a'_0$ has linear coefficient one after correction.

<a name="section-6C"></a>

### 6C. Varying the boundary word

Let $\mathcal A_k$ consist of $\omega=(\mathrm{ABC})^4$ followed by $k$ words of length nine and one of length six, each dominant and balanced.

<a name="prop:strip-sum"></a>

**Lemma 6C.1.** Every nonzero $\mu(\pi(a),y_k)$ for $a\in\mathcal A_k$ is a power of two. Let $[t^j]\Phi_k(t)$ count the words with coefficient $2^j$. Then

$$
\Phi_0(t)=1,\qquad \Phi_1(t)=2+t,\qquad \Phi_{k+2}(t)=3\Phi_{k+1}(t)+(2+t)\Phi_k(t).
$$

In particular, the sum of these mu-coefficients is $4^k$.

<a name="proof-prop:strip-sum"></a>

*Proof of [Lemma 6C.1](#prop:strip-sum).*

Only six of the $42$ possible middle words survive in degree zero. Their transfers on the states $(\mathrm{ABC},*)$ are as follows, with $E_{ij}$ the matrix unit.

$$
\begin{array}{lc}
 \text{middle word}&\text{transfer}\\ \hline 
 \mathrm{ABCABCABC}&K\\
 \mathrm{AABBACBCC},\ \mathrm{AABCBCABC}&E_{21}\\
 \mathrm{ABABACBCC},\ \mathrm{ABACBCABC},\ \mathrm{ABCAABBCC}&E_{11}\\ 
\end{array}
$$

The local tables give no transitions to other states. Of the five possible tails, only the two in [Figure 35](#fig:strip-states) contribute in degree one. A given word specifies at most one path from the initial state $*$, and its terminal word specifies the final state. Thus its nonzero entry is $2^j$, where $j$ counts uses of the weight-two arrow. Mark that arrow by $t$ and sum over all words. This gives

$$
\Phi_k(t)=(0,1)\begin{pmatrix}3&1\\2+t&0\end{pmatrix}^{k}\binom11 .
$$

The characteristic polynomial gives the recurrence. At $t=2$ both row sums are four, giving $\Phi_k(2)=4^k$.

Varying the blocks reduces the all-$\mathrm{ABC}$ length gap by at most $9k+3$, so all words considered have length below $\ell(y_k)$. For comparable pairs the linear term gives $\mu$ as above. For incomparable pairs it vanishes by triangularity. For instance, at $k=1$ the word $\omega\mathrm{AAABBBCCC}\mathrm{AABBCC}$ has gap $29$. Its permutation has eight entries at most $15$ in its first $18$ positions, whereas $y_1$ has nine. Hence the pair is incomparable.

<a name="statement-6C.2"></a>

**Example 6C.2.** $\Phi_3(t)=28+16t+t^2$. There are $28$ words with $\mu=1$, sixteen with $\mu=2$ and one with $\mu=4$.

<a name="sub:all-top"></a> <a name="section-6D"></a>

### 6D. The all-top chain

Fork the negative legs of the all-top chain in [Section 3](#sec:chains), obtaining $W_n^+,R_n^+$ on $3k$ positive ends, where $k=3n+3$. Before forking, take the leftmost leg (the lower one in a tie) to be positive. Start just before that leg and read clockwise. Let $c_n^+$ be the leading tensor word of $W_n^+$ and put $y_n^+=\pi(c_n^+)$. For $J=S_k\times S_k\times S_k$, write $(S_{3k})^J$ for the minimum-length representatives of the cosets $xJ$.

<a name="prop:square-mass"></a>

**Lemma 6D.1.** For $x\in(S_{3k})^J$, every $\mu(x,y_n^+)$ is zero or one. The number of ones is

$$
\sum_{x\in(S_{3k})^J}\mu(x,y_n^+)^2=
 \begin{cases}
 66,& n=1,\\
 169\cdot3^{n-2}+9n-2,& n\ge2.
 \end{cases}
$$

<a name="proof-prop:square-mass"></a>

*Proof.*

By [Lemma 3E.1](#thm:chain-order), $W_n-R_n$ is the class of one self-dual indecomposable in characteristic zero. Each fork multiplies its normalized double by $1+v^2$, by digon removal. The forked complement still has scalar degree-zero endomorphisms and none in negative degrees. Hence $B_n^+=W_n^+-R_n^+$ is the dual canonical vector with leading word $c_n^+$.

Write $u_a$ for the standard tensor coordinate of $B_n^+$ at $a$. We compare two counts. First, the dot product of the standard coordinates of webs $f,g$ on $b$ output legs is $v^b\langle \overline f g\rangle$, extended bilinearly, with the bracket in $v$ as in [Lemma 2B.1](#lem:mixed-hom). Indeed, transposing a split gives $v$ times the reflected merge ([G+26c](#ref-G26b), §3C). For a cup the factor is $v^2$ since the cup and cap entries on $\mathrm{AC},\mathrm{BB},\mathrm{CA}$ are $(1,v,v^2)$ and $(v^{-2},v^{-1},1)$. Reversing a generator inverts the factor, so the total power of $v$ is the increase in boundary size.

Now $u_{c_n^+}=1$ and all other $u_a$ lie in $v\mathbb Z[v]$. Thus the coefficient of $v^2$ in the normalized double is $\sum_{a\ne c_n^+}([v]u_a)^2$. For each balanced word $a\ne c_n^+$, $[v]u_a=\mu(\pi(a),y_n^+)$ by the parabolic calculation in [Section 6B](#sub:strip-transfer). [Section CB](#app:second-coefficient) evaluates this sum of squares, and [Section CC](#app:row-count) sums the linear terms by adding one cell at a time. Both give $169\cdot3^{n-2}+9n-2$ for $n\ge2$ and $66$ for $n=1$. Each $[v]u_a$ is a nonnegative integer, so equality forces every one to be zero or one.

<a name="sec:annular"></a> <a name="section-7"></a>

## 7. From flowers to large group cohomology

Finally, let us put everything on an annulus. The web gives us an affine permutation, and counting tableaux bounds its coefficients.

<a name="sub:annular-reading"></a> <a name="section-7A"></a>

### 7A. Reading the annular webs

[Figure 37](#fig:annular) shows the annular symmetric webs for three near-Steinberg examples ([SX10](#ref-SX10), [Lüb20](#ref-Lue20), [G+26a](#ref-G26a)). Start at the bottom with a single strand of thickness $N=2m+1$. Reading upwards, thickness splits at a fork and adds at a merge. A strand leaving at one dashed edge continues at the same height on the other. [Figure 38](#fig:annular-first-sweep) follows the first sweep for $m=4$.

<a name="fig:annular"></a>

**Figure 37.** The near-Steinberg webs for $m=4,5,6$. They have $21$, $36$ and $59$ interior hexagons, respectively. The numbers inside the faces mark the pentagons and heptagon between consecutive backward sweeps ([Appendix B](#app:faces)). [Drawing](../Hexagonal_webs.pdf#page=34)

<a name="fig:annular-first-sweep"></a>

**Figure 38.** The first forward sweep for $m=4$, on the annulus and cut open. The gold strand leaves the strip on the right and returns on the left, where $4+4=8$. [Drawing](../Hexagonal_webs.pdf#page=35)

For $m\ge2$ let ${}W_f=S_N$ with longest element $w_0$. Put $\rho=(m,m-1,\ldots,-m)$, $\theta=e_1-e_N$ and $\lambda=\rho-\theta$, where the $e_i$ are the standard coordinate vectors. We write the affine window of $w$ as $[w(1),\ldots,w(N)]$, with $w(i+N)=w(i)+N$, and use the translation convention $t_\nu(i)=i+N\nu_i$ for $1\le i\le N$. The web determines an affine permutation $C_m=u_mw_0$ as follows. Take

$$
z=(m-1,\,-m+1,-m+2,\ldots,m-1,\,-m+1),
$$

interchanging the last two entries when $m$ is odd. We read these windings from the three sweeps in [Appendix B](#app:faces), with $z_i$ indexed by residue $i$ before sorting the window. The numbers $i-Nz_i$, $1\le i\le N$, give the window of $u_m$ in increasing order and that of $C_m$ in decreasing order. In particular, $C_m$ is longest in $C_m{}W_f$.

To locate $C_m$ in a double coset, start with the translation $t_\rho$. Its descending window has entries $i+N(m+1-i)$. Left multiplication by $s_0$ moves the two extreme residues across the cut. This lowers the highest winding by one and raises the lowest by one, giving the windings of $\lambda$. For odd $m$ also multiply on the left by $s_{N-1}$. The resulting window is that of $C_m$, so $C_m\in{}W_f t_\lambda{}W_f$.

For $C\in{}W_f t_\lambda{}W_f$ longest in $C{}W_f$, set

$$
h_C(v)=v^{\ell(C)-\ell(w_0)}P_{w_0,C}(v^{-2}),\qquad
 a=\binom N2,\qquad d_*=m(m-1)+(m-2)^2.
$$

The top possible KL coefficient is $[v]h_C$ when the length gap is odd. Each increase of two in the $v$-degree lowers the KL degree by one. We bound these coefficients by counting tableaux.

<a name="cor:affine"></a>

**Lemma 7A.1.** Fix $m\ge2$. For all sufficiently large primes $p$, the group $G=\operatorname{PSL}_{2m+1}(\mathbb F_p)$ has a faithful absolutely irreducible $\mathbb F_pG$-module $V_{m,p}$ that satisfies each of the three bounds in [Theorem 1E.3](#thm:affine) for $C=C_m$, with $\dim_{\mathbb F_p} H^d(G,V_{m,p})$ in place of $[v^d]h_{C_m}(v)$ and the same degree ranges. In each bound the degree can be chosen before $p$.

For $m\ge4$ the web has $H_m=2m^2-m-7-2\varepsilon$ interior hexagons, three pentagons and $2+\varepsilon$ heptagons, where $\varepsilon=m\bmod 2$ (see [Appendix B](#app:faces)). Thus the first estimate of [Theorem 1E.3](#thm:affine) gives a coefficient at least $2^{H_m/4-O(m\log m)}$ within $O(m^2)$ degrees of the degree-one coefficient. The full length gap has order $N^3$.

<a name="sub:averaging"></a> <a name="section-7B"></a>

### 7B. From spherical to ordinary coefficients

<a name="sec:averaging"></a>

Let $n_\lambda$ be the longest element of ${}W_f t_\lambda{}W_f$. The spherical formula ([NR03](#ref-NR03), Theorem 3.17(d)) reads $h_{n_\lambda}(v)=K_{\lambda,0}(v^2)$, where $K_{\lambda,0}(t)$ is the weight-zero Kostka–Foulkes polynomial. The substitution $t=v^2$ doubles degrees. The following lemma accounts for the remaining shift.

<a name="lem:affine-averaging"></a>

**Lemma 7B.1.** If $[t^j]K_{\lambda,0}(t)=A>0$, each $C$ in [Theorem 1E.3](#thm:affine) satisfies $[v^d]h_C(v)\ge A/N!$ for some $1\le d\le 2j+a$.

<a name="proof-lem:affine-averaging"></a>

*Proof.*

Consider $\underline H_{w_0}\underline H_C$. Left multiplication by a finite simple reflection preserves the lower Bruhat ideal of $n_\lambda$, so the product is supported there. Write $n_\lambda=xCy$ with $x,y\in{}W_f$. Since $Cy\le C$, the standard term at $Cy$ occurs in $\underline H_C$ at $v=1$, and multiplying by $x$ gives $n_\lambda$. All terms are positive at $1$. Thus the coefficient $c(v)$ of $\underline H_{n_\lambda}$ in the KL basis is nonzero. It is bar-invariant with nonnegative coefficients ([EW14](#ref-EW14)).

The coefficient of the standard basis element $H_{w_0}$ in $\underline H_C$ is $h_C(v)$. Project $\underline H_C$ onto the standard basis elements indexed by ${}W_f$. Its finite right descents force this projection to be $h_C\underline H_{w_0}$. Left multiplication by $\underline H_{w_0}$ preserves the span of each coset ${}W_f y$. Comparing the standard $w_0$-coordinates gives

$$
p_f(v)h_C(v)\ \ge_{\rm coeff}\ c(v)h_{n_\lambda}(v),
$$

where $\ge_{\rm coeff}$ means coefficientwise and $p_f$ is the symmetric Poincaré polynomial of ${}W_f$, with $\underline H_{w_0}^2=p_f(v)\underline H_{w_0}$. Choose an exponent $b\le0$ in $c(v)$. In degree $2j+b$ the right-hand side is at least $A$. As $p_f(1)=N!$ and its support lies in $[-a,a]$, some coefficient of $h_C$ in degree at most $2j+a$ is at least $A/N!$. Finally $w_0<C$, so $h_C\in v\mathbb Z[v]$.

<a name="sec:charge"></a> <a name="section-7C"></a>

### 7C. Counting low-charge tableaux

Put $c=m-1$ and shift $\lambda$ by $(c^N)=(c,\ldots,c)$. Then $K_{\lambda,0}(t)$ counts semistandard tableaux of this shape with $m-1$ copies of each letter, weighted by charge ([NR03](#ref-NR03), Theorem 4.12). We construct some of them by choosing the shapes of the subtableaux on $1,\ldots,i$. These shapes are the rows of a Gelfand–Tsetlin pattern. Entry $(i,j)$ counts the boxes in tableau row $j$ with entries at most $i$. In the charge scan, a wrap from $i$ to $i+1$ means restarting at the right end of the reading word to find the next $i+1$. It contributes $N-i$ to the charge. See [Figure 39](#fig:charge-roundings).

<a name="fig:charge-roundings"></a>

**Figure 39.** The first free choice for $m=4$. The two blue entries interlace with the same neighbors. The right-hand choice forces a wrap from $6$ to $7$, of charge $9-6=3$. [Drawing](../Hexagonal_webs.pdf#page=36)

Start row $i$ with entries $B_{ij}=(N+i)/2-j-1$, $1\le j\le i$. For $i\ge2$, subtract one from the first entry and add one to the last. This fixes the odd rows. Take row two to be $(m-1,m-1)$. The entries in each remaining even row are half-integers. Group them in consecutive pairs and round one entry of each pair up and the other down. In the first and last pairs always round the left entry up. Each middle pair gives a choice, as in [Figure 39](#fig:charge-roundings). Every rounded entry interlaces with the adjacent odd rows. The row sums are $i(m-1)$ and the final row is the shifted $\lambda$. This gives $2^{(m-1)(m-2)/2}$ distinct tableaux.

<a name="statement-7C.1"></a>

**Lemma 7C.1.** The charge polynomial of these tableaux is

<a name="eq:charge-product"></a>

**Equation 7C.2.**

$$
t^{m(m-1)}\prod_{s=3}^{m}\left(1+(2^{s-2}-1)t^{N-2s}\right)
 \ \le_{\rm coeff}\ K_{\lambda,0}(t).
$$

<a name="proof-statement-7C.1"></a>

*Proof.*

Read the tableau from bottom to top and each row from left to right. In the right-to-left charge scan, matching $i$ to $i+1$ without wrapping requires the latter in a strictly lower row. Let $a_i(r)$ count the letters $i$ in the top $r$ rows. The number of wraps at this step is the maximum of zero and the deficits $a_{i+1}(r)-a_i(r-1)$. Indeed, these prefixes give all obstructions to a matching because the eligible sets are nested. The greedy rule attains the bound by taking the nearest eligible letter, or the rightmost remaining letter on a wrap.

Write $S_i(r)$ for the sum of the first $r$ entries of pattern row $i$, padding with zeros. For $r\le i$ the deficit is

$$
S_{i+1}(r)-S_i(r)-S_i(r-1)+S_{i-1}(r-1).
$$

For $r>i$ it vanishes. The base sum is $r(N+i-r-3)/2$, with endpoint correction $-1$ for $0<r<i$ and zero at the ends. Rounding adds $\epsilon_i(r)=\pm\tfrac12$ for even $i$ and odd $r$, and zero otherwise. In the deficit the base contributes $1/2$, the endpoint correction is nonpositive, and at most one rounding error survives. Each step therefore wraps at most once, contributing $N-i$ when it does.

Steps $i=1,2$ have no wrap. Every odd step $i\ge3$ wraps, as its deficit at $r=1$ is one. Together these steps contribute $m(m-1)$. For $i=2s$, the rounding term is $-\epsilon_i(u)$ at the odd member $u$ of $\{r-1,r\}$. A free pair beginning at $u$ has zero endpoint correction at $r=u$. Thus the step wraps precisely when some free pair rounds down first. Of the $2^{s-2}$ choices in row $2s$, exactly one avoids the wrap ($s\ge2$). The rows are independent, giving [(7C.2)](#eq:charge-product).

<a name="statement-7C.3"></a>

**Example 7C.3.** For $m=4$ the product is $t^{12}(1+t^3)(1+3t)$. In degrees $12,13,15,16$ our construction gives $1,3,1,3$ tableaux, respectively. The corresponding coefficients of the full Kostka–Foulkes polynomial are $25$, $59$, $255$ and $469$.

Since each step wraps at most once, these tableaux have charge at most $a$. Some charge therefore occurs at least $2^{(m-1)(m-2)/2}/(a+1)$ times. More precisely the top charge in [(7C.2)](#eq:charge-product) is $d_*$ and its coefficient is $\prod_{j=1}^{m-2}(2^j-1)$. [Lemma 7B.1](#lem:affine-averaging) now gives the first bound in [Theorem 1E.3](#thm:affine).

<a name="prop:charge-walks"></a>

**Lemma 7C.4.** For every $\delta>0$ there is a $K_\delta$ such that, for all sufficiently large $m$ and every $C$ in [Theorem 1E.3](#thm:affine),

$$
\max_{1\le d\le K_\delta m^2}[v^d]h_C(v)\ge 2^{(1-\delta)m^2}.
$$

<a name="proof-prop:charge-walks"></a>

*Proof.*

Allow more roundings in each even row $2s\ge4$. Fix $h\ge1$, keep the endpoint pairs, and round the $2s-4$ middle entries according to a walk from $0$ to $0$ in $[-h,h]$, taking steps $+1$ for up and $-1$ for down. Its height is twice the cumulative rounding error. Interlacing is unchanged and the row sum is preserved. In a deficit the doubled errors at $r$ and $r-1$ have opposite parity, each of absolute value at most $h$. Thus the rounding contribution is at most $(2h-1)/2$. There are at most $h$ wraps per step and the charge is at most $ha$.

Let $T_h$ be the adjacency matrix of the path on $-h,\ldots,h$. The number of walks is $(T_h^{2s-4})_{00}$. Its top eigenvalue is $\gamma_h=2\cos(\pi/(2h+2))$, and the squared central coordinate of the normalized sine eigenvector is $1/(h+1)$. Since the power is even, the number of walks is at least $\gamma_h^{2s-4}/(h+1)$. Multiply over $3\le s\le m$, pigeonhole the charges, and apply [Lemma 7B.1](#lem:affine-averaging). This gives

$$
\max_{1\le d\le(2h+1)a}[v^d]h_C(v)
 \ \ge\ \frac{\gamma_h^{(m-1)(m-2)}}{(h+1)^{m-2}(ha+1)N!}.
$$

Fix $h$ with $\log_2\gamma_h>1-\delta$ and let $m$ grow.

<a name="section-7D"></a>

### 7D. The first spherical charges

How far above the first charge does exponential growth begin? Write $g_j=[t^j]K_{\lambda,0}(t)$. The positive coordinates of $\lambda$ form $\gamma=(m-1,m-1,m-2,\ldots,1)$, of size $k=m(m+1)/2-1$. The negative coordinates are their opposites in reverse order. Extend each row of $\gamma$ by $h$ boxes, as below. See [Figure 40](#fig:affine-band).

<a name="fig:affine-band"></a>

**Figure 40.** The staircase $\gamma$ (gray) and the band of new boxes for $m=4$, $h=2$. Boxes on one antidiagonal carry the same row-plus-column number and can be filled in any order. [Drawing](../Hexagonal_webs.pdf#page=37)

<a name="prop:first-charges"></a>

**Lemma 7D.1.** The first nonzero term occurs in degree $k$, and $(g_k,g_{k+1},g_{k+2})=(1,m-1,(m-1)^2)$. For each integer $h\ge1$,

$$
\max_{k\le j\le k+hm} g_j\ge
 \frac{(m!)^{2h}}{m^2(hm)!\sum_{u=0}^{hm}p(u)},
$$

where $p(u)$ counts the partitions of $u$.

<a name="proof-prop:first-charges"></a>

*Proof.*

Write $V(\nu)$ for the irreducible $\operatorname{GL}_N$-module of highest weight $\nu$. Let $M_d$ be the multiplicity of $V(\lambda)$ in $\operatorname{Sym}^d(\mathfrak{gl}_N)$. By Kostant’s harmonic decomposition ([LL20](#ref-LL20), Proposition 2.1(1), equation (4)),

$$
\sum_{d\ge0}M_dt^d=K_{\lambda,0}(t)\prod_{i=1}^N(1-t^i)^{-1}.
$$

By Cauchy’s formula, $M_d$ sums the multiplicities in $\operatorname{End}(V(\mu))$ for partitions $\mu$ of $d$ of length $\ell(\mu)\le N$. Twisting by the $(m-1)$st power of the determinant identifies the summand with the Littlewood–Richardson coefficient $c_{\lambda+(c^N),\mu}^{\mu+(c^N)}$, where $c=m-1$. This forces $\gamma\subseteq\mu$, so $g_j=0$ for $j<k$.

If $\ell(\mu)\le m+1$, the skew shape $(\mu+(c^N))/(\lambda+(c^N))$ consists of $\mu/\gamma$ to the right of column $c$ and a rotated $\gamma$ below and to the left. The components share no rows or columns. Hence the multiplicity in $\operatorname{End}(V(\mu))$ is the coefficient of $s_\mu$ in their Schur product,

$$
[s_\mu]\bigl(s_{\mu/\gamma}s_\gamma\bigr)
 =\sum_\tau(c_{\gamma,\tau}^{\mu})^2.
$$

In degree $k$ only $\gamma$ contributes. In degree $k+1$ any of the $m$ addable boxes contributes one. In degree $k+2$ two distinct addable boxes contribute two, a horizontal domino in the first row contributes one, and a vertical domino in the equal first two rows contributes one. The remaining shape $(\gamma,1,1)$ contributes zero because the first $m$ coordinates of its highest weight $\mu-w_0\mu$ in $\operatorname{End}(V(\mu))$ sum to $k-1$, while those of $\lambda$ sum to $k$. Thus $(M_k,M_{k+1},M_{k+2})=(1,m,2\binom m2+2)$. Dividing by the invariant series, which starts $1+t+2t^2$, gives $(1,m-1,(m-1)^2)$ for the first three coefficients.

For the bound take $\mu=\gamma+(h^m)$. As in [Figure 40](#fig:affine-band), $\mu/\gamma$ has a first antidiagonal of size one, then $h-1$ of size $m$, then one of size $m-1$. Fill by increasing antidiagonal, in any order within each. This gives at least $(m!)^h/m$ standard tableaux. Write $f^\nu$ for the number of standard tableaux of a straight or skew shape. The skew character decomposition and Cauchy–Schwarz give

$$
f^{\mu/\gamma}=\sum_\tau c_{\gamma,\tau}^\mu f^\tau,
 \qquad (f^{\mu/\gamma})^2\le(hm)!\sum_\tau(c_{\gamma,\tau}^\mu)^2.
$$

Thus $M_{k+hm}\ge (m!)^{2h}/(m^2(hm)!)$. In the harmonic formula this multiplicity is a sum of $g_k,\ldots,g_{k+hm}$ with total weight at most $\sum_{u=0}^{hm}p(u)$, as claimed.

Fix $0<\epsilon<1/e$ and take $h=\lfloor\epsilon m\rfloor$. Stirling’s formula and $\log\sum_{u=0}^{hm}p(u)=O(\sqrt{hm}+\log(hm+1))$ give a coefficient at least $2^{(\epsilon\log_2(1/(e\epsilon))-o(1))m^2}$ within $\epsilon m^2$ charges of $k$. By [Lemma 7B.1](#lem:affine-averaging), the same exponential rate holds in each $h_C$ in some degree between $1$ and $2k+2\epsilon m^2+a$. The lower edge $k$ is specific to spherical charge. For any $\epsilon>0$, choosing $0<\epsilon'<\min(\epsilon,1/e)$ gives some $g_j\ge 2^{c_\epsilon m^2}$ with $k\le j\le k+\epsilon m^2$ for large $m$.

<a name="section-7E"></a>

### 7E. The mean charge

<a name="prop:mean-charge"></a>

**Lemma 7E.1.** The mean charge of a weight-zero tableau of shape $\lambda$ (after shifting) is of order $N^{5/2}$. Each $h_C$ in [Theorem 1E.3](#thm:affine) has a coefficient at least $2^{a-O(N\log N)}$ in degree at most $2a\sqrt{N+1}+a$.

<a name="proof-prop:mean-charge"></a>

*Proof.*

Write $m_\eta=\dim V(\lambda)_\eta$. In the Weyl dimension formula each root between two interior indices contributes a factor two. The other factors are at least one. There are at most $(N-2)^N$ weights, since their coordinates lie in $[-(m-1),m-1]$. The root operator moving one unit from a positive to a negative coordinate is injective on that weight space. Iterating shows that $m_0$ is maximal. Hence $m_0\ge 2^{\binom{N-2}{2}}/(N-2)^N$.

Let $J$ be the charge of a uniformly chosen weight-zero tableau. Fix a root $\alpha$. Of the $\mathfrak{sl}_2$-strings in direction $\alpha$ through weight zero, choose one uniformly, counting multiplicities. Write $K$ for its half-length. Then $q_j=\Pr(K\ge j)=m_{j\alpha}/m_0$ is independent of $\alpha$ by Weyl symmetry. The two means are related by

$$
\mathbb E[J]=K'_{\lambda,0}(1)/m_0
 =\sum_{\alpha>0}\sum_{j\ge1}m_{j\alpha}/m_0=a\,\mathbb E[K].
$$

Indeed, differentiating $\prod_{\alpha>0}(1-te^{-\alpha})^{-1}$ at $1$ multiplies its value by $\sum_{\alpha>0}\sum_{j\ge1}e^{-j\alpha}$. Multiply by the Weyl numerator and take the constant term.

The Cartan part of the quadratic Casimir vanishes on the zero-weight space. The root contribution $E_\alpha F_\alpha+F_\alpha E_\alpha$ is $2K(K+1)$ at the middle of a string. Taking traces gives

$$
\mathbb E[K(K+1)]=\frac{(\lambda,\lambda+2\rho)}{2a}
 =\frac{N+1}{4}-\frac{4N-6}{N(N-1)}.
$$

Thus $\mathbb E[J]\le a\sqrt{N+1}/2$. At least half the tableaux have charge at most $a\sqrt{N+1}$. Dividing $m_0/2$ by the number of these possible charges and applying [Lemma 7B.1](#lem:affine-averaging) gives the claimed coefficient.

For the lower bound on the mean, the weights $j\alpha$ correspond to tableau contents $(m-1)^N+j(e_u-e_v)$ for $\alpha=e_u-e_v$. Thus the $q_j$ are log-concave by ([H+22](#ref-HMMS22), Theorem 2). Since $q_0=1$, the decreasing successive ratios on the positive support give $q_{i+j}\le q_iq_j$. With $s=\mathbb E[K]$ this gives $\mathbb E[K(K-1)]/2=\sum_{i,j\ge1}q_{i+j}\le s^2$. The Casimir identity now gives $s\asymp\sqrt N$, as required.

<a name="proof-thm:affine"></a>

*Proof of [Theorem 1E.3](#thm:affine).*

The first bound follows from [(7C.2)](#eq:charge-product) and [Lemma 7B.1](#lem:affine-averaging), the second from [Lemma 7C.4](#prop:charge-walks), and the third from [Lemma 7E.1](#prop:mean-charge).

<a name="section-7F"></a>

### 7F. From the web to group cohomology

<a name="proof-cor:affine"></a>

*Proof of [Lemma 7A.1](#cor:affine).*

Choose $C=C_m$ and let $d$ be any of the degrees supplied by [Theorem 1E.3](#thm:affine). We choose $p$ after $d$. We will obtain $V_{m,p}$ from the simple module of highest weight $u_m^{-1}\cdot_p0$. Our shifted action at $p$ is $(t_\nu\sigma)\cdot_p\eta=\sigma(\eta+\rho)+p\nu-\rho$. Order the residues $i_j$ by decreasing $z_{i_j}$, breaking ties by increasing residue, using the windings from [Section 7A](#sub:annular-reading). For even and odd $m$ this gives, respectively,

$$
(1,N-1,N-2,\ldots,2,N),\qquad
 (1,N,N-2,N-3,\ldots,2,N-1).
$$

For $\sigma(j)=i_j$, the window gives $u_m=t_{-z}\sigma$. The shifted action then gives the coordinates $pz_{i_j}+j-i_j$ of $u_m^{-1}\cdot_p0$. For $p>N$ the successive differences lie in $[0,p-1]$, so the weight is $p$-restricted. It is regular and nonzero, and its coordinates sum to zero.

In the convention of ([G+26a](#ref-G26a), §6B), the spherical formula and KL inversion give the following formula for the parabolic KL coefficient $m_{e,u_m^{-1}}(v)$:

$$
m_{e,u_m^{-1}}(v)=v^{\ell(u_m)}P_{w_0,w_0u_m^{-1}}(v^{-2})
                =h_{C_m}(v).
$$

Here $\ell(C_m)=\ell(u_m)+\ell(w_0)$. Take $p$ large enough for the eventual character formula and $p>(4d+1)(N-1)$ for every chosen $d$. By ([Lüb20](#ref-Lue20), Theorem 4.5), $[v^d]h_{C_m}$ is the degree-$d$ cohomology dimension for the algebraic group with this simple highest-weight module. The finite group $\operatorname{SL}_N(\mathbb F_p)$ has the same cohomology with the restricted module by ([B+01](#ref-BNP01), Theorem 7.5) with $s=d$, $r=1$ and $\nu=0$. The module has an absolutely irreducible $\mathbb F_p$-form ([Lüb20](#ref-Lue20), Proposition 5.3(a),(b)). Its root-lattice highest weight makes the center act trivially. Quotienting by the center preserves cohomology since its order is prime to $p$. The resulting nontrivial module for the simple group $\operatorname{PSL}_N(\mathbb F_p)$ is faithful.

For $m=4$ the weight $u_4^{-1}\cdot_9 0$ is $(6,7,7,7,7,7,7,6)$ in fundamental weight coordinates. Scott and Sprowl use this weight at affine parameter $9$ and label it by $b$ with $b\cdot_9(-2\rho)=u_4^{-1}\cdot_9 0$ ([SS16](#ref-SS16), §2). Since $-2\rho=w_0\cdot_9 0$ and $0$ is regular, $bw_0=u_4^{-1}$. Conjugating by $w_0$ changes their negative affine wall to our positive one and fixes the lower index $w_0$. Inverting the indices then gives $(w_0bw_0)^{-1}=u_4w_0=C_4$. Scott and Sprowl compute the coefficient modulo $2^{64}$, and ([Lüb20](#ref-Lue20), Theorem 4.7) gives the exact value.

<a name="section-7G"></a>

### 7G. How good are the bounds?

Guralnick and Tiep ask how $\dim H^1$ can grow with rank and raise the question of higher cohomology ([GT11](#ref-GT11), pp. 545–546). In defining characteristic the root system and $d$ bound $\dim H^d(G,V)$ uniformly over irreducible $V$ ([B+15](#ref-BNPPSS15), Theorem 1.2.1), with an explicit rank bound for $d=1$ in ([PS14](#ref-ParSte14), Theorem B). The degree $d$ in our argument can grow with $m$. How fast the near-Steinberg degree-one coefficient grows, or equivalently how fast $\dim H^1$ grows for this family in large characteristic ([And86](#ref-And86), [B+01](#ref-BNP01), [Lüb20](#ref-Lue20)), remains open. However, the third bound in [Theorem 1E.3](#thm:affine) has the best possible leading exponent uniformly over the double coset. At its longest element $n_\lambda$ the coefficients sum to $\dim V(\lambda)_0$ by the spherical formula ([NR03](#ref-NR03), Theorem 3.17(d)), and Weyl’s dimension formula bounds this by $2^{N(N-1)/2}$, with a factor of at most two per positive root.

<a name="sec:methods"></a> <a name="section-8"></a>

## 8. Computations, human contribution and AI declaration

See ([G+26b](#ref-Gcode)) for our code repository.

<a name="section-8A"></a>

### 8A. Computations

The source archive includes the programs and exact tables. From the archive root, run `python3 -B code/verify.py` to reproduce the checks below. The binary double and strip use local tables to prove statements for arbitrary lengths. The nil Hecke, charge and annular face checks are for individual examples.

1.  *Flowers.* Two counts give the binary scalar, one by multiplying the transfer matrices and one by orienting the red edges. For $n=13$ we also reduce the mixed closure by squares and digons before cutting off any prisms. The double uses six states for ordinary chains and $23$ for binary webs. The full state, cap and matrix tables for binary webs are in `code/binary-double-tables.json`. The program `code/binary_matrix_audit.py` recomputes them independently.

2.  *Flags.* Tropical braid moves and standardization of the boundary-depth tableaux give the Schubert labels. In $S_8$ and $S_{13}$ the nil Hecke calculation gives the local forms directly. In $S_{18}$ we use Bruhat order to discard masks that cannot reach the lower label $x$ in [Example 4E.2](#ex:three-flower-form).

3.  *Finite coefficients.* Direct contraction gives $66$, $185$ and $532$ degree-one coordinates for the open all-top chains of one, two and three flowers, respectively. For the strip, `code/check_strip.py` verifies all $27$ prefix columns, $42$ middle readouts and five terminal readouts. The script `code/check_strip_faces.py` checks the strip’s six-cycles and their attachments.

4.  *Annular coefficients.* The charge checks run through $m=7$ and the face counts through $m=30$. The optional SageMath checks compare the first three Kostka–Foulkes coefficients with the staircase calculation and the mean charge with root-weight multiplicities.

<a name="section-8B"></a>

### 8B. Human contribution

This paper has a slightly convoluted, but very human, history. In another world, it could have been part of the third author’s PhD thesis. Modulo memory flaws, here is how it went.

While working on ([M+14](#ref-MPT14)), Mackaay, Pan and the third author talked about studying the modular behavior of foams. The verdict at the time was “no one cares” (blissful ignorance) so the paper stayed over $\mathbb{C}$. The connections were already there, albeit not in a fully fledged form. Ben Webster had suggested using skew Howe duality to relate the web algebra to cyclotomic KLR algebras ([M+14](#ref-MPT14), Proposition 5.18), and Mackaay and the fourth author had related the diagrammatic Soergel category to foams ([MV10](#ref-MV10)). The flower was also already there and one of the examples that mattered. The authors of ([M+14](#ref-MPT14)) missed it in the first arXiv version, and Mikhail Khovanov pointed it out to them.

Anyway, that is how life goes, and it took about fifteen years and the work on ([G+26c](#ref-G26b), [G+26a](#ref-G26a)) for us to come back to the modular question. From there it went much as in those papers, and was short and sweet. The other directions are natural continuations of ([G+26c](#ref-G26b), [G+26a](#ref-G26a)).

<a name="section-8C"></a>

### 8C. AI declaration

We knew what should work, and ChatGPT and Codex helped with the missing pieces, from exploring constructions and developing mathematical arguments to implementing and running the checks, drawing figures, and drafting and revising the manuscript.

<a name="app:prefix"></a> <a name="section-A"></a>

## Appendix A. The finite prefix calculation

The proof of [Theorem 1E.2](#thm:strip) uses only the negative part of the prefix and two constant-term calculations. Start with one input word $s$ of length three on $\mathrm{A},\mathrm{B},\mathrm{C}$ in degree zero. Read the operator string for $P$ in [Section 6B](#sub:strip-transfer) from right to left, building the web in [Figure 36](#fig:finite-prefix-web) from the bottom up. At each $Y$ replace one letter, and at each $H$ replace two, using the tensor rules of ([G+26c](#ref-G26b), §3C). Add degrees and collect equal words.

Put $\omega=(\mathrm{ABC})^4$. Only three of the $27$ inputs contribute in negative degree. The table lists every such output, each with coefficient one. Here $\mathcal E$ is a set of fourteen words.

$$
\begin{array}{ccc}
\text{input}&\text{degree}&\text{output}\\\hline 
\mathrm{ABC}&-2&\omega\\
\mathrm{ABC}&-1&\mathcal E\\
\mathrm{ACB},\mathrm{BAC}&-1&\omega\\
\end{array}
\qquad
\begin{array}{ll}
\text{six words in }\mathcal E &\\[2pt]
\mathtt{AABACBBACBCC} & \mathtt{ABCABABACBCC}\\
\mathtt{AABACBCBCABC} & \mathtt{ABCABACBCABC}\\
\mathtt{AABBCCABCABC} & \mathtt{ABCABCAABBCC}
\end{array}
$$

The remaining eight words in $\mathcal E$ come from replacing one $\mathrm{ABC}$ in $\omega$ by $\mathrm{ACB}$ or $\mathrm{BAC}$.

Recall from [Section 6B](#sub:strip-transfer) that $\tau$ and $\eta$ are the tripod and its merge. Subtracting $v\tau^4\eta$ cancels $v^{-2}\omega$ in the $\mathrm{ABC}$ column. Multiplication by $\Delta^{-1}$ raises the degree in the three listed columns by one, leaving only polynomial entries. In the corrected prefix the $\mathrm{AAA}$ column has a single constant term, $\mathtt{AABABBAACACC}$ with coefficient one. In the $\omega$ row every three-strand column has constant term zero, and the scalar column $*$ has constant term one. The script `check_strip.py` carries out the same expansion.

<a name="app:faces"></a> <a name="section-B"></a>

## Appendix B. Face counts in the annular webs

Read the web from the inner boundary out. The $L=2m-1$ positions are numbered cyclically from zero. The indices in the moves are taken modulo $L$, with the seam between positions $L-1$ and $0$. Initially position zero carries thickness $N=2m+1$, and every other position is empty. A move of thickness $a$ splits the source strand if any thickness stays behind. It merges two strands if the target is occupied. See [Figure 38](#fig:annular-first-sweep).

The index $t$ counts complete sweeps in each direction, starting at zero. Within a sweep, visit the positions $i$ in the listed order. The first row below gives [Figure 38](#fig:annular-first-sweep) at $m=4$, $t=0$. Use all three rows in order to draw the webs in [Figure 37](#fig:annular). Here $\varepsilon=m\bmod 2$.

$$
\begin{array}{llll}
\text{sweep}&t&\text{order of }i&\text{move and thickness}\\ \hline 
\text{forward}&0,\ldots,m-2&0,\ldots,L-1&i\to i+1,\quad a=m-t+\mathbf1_{\{i<m-1-t\}}\\
\text{partial}& &0,\ldots,L-2-\varepsilon&i\to i+1,\quad a=1\\
\text{backward}&0,\ldots,m-2&L-1,\ldots,0&i+1\to i,\quad a=m-1-t+\mathbf1_{\{i\ge m+t\}}\\ 
\end{array}
$$

To read the leading term, label each unit of thickness by the period of its input column in the periodic Schur matrix. All labels start at zero. A forward move takes the smallest labels in the source row, and a backward move takes the largest ([LL17](#ref-LaiLuo17), Algorithm 3.2 and Lemma 3.3). These choices give the largest term at each move. The bidiagonal multiplication formulas have coefficients in $\mathbb N[v,v^{-1}]$ ([LL17](#ref-LaiLuo17), Lemma 3.1), so this term survives. The Demazure product is monotone in Bruhat order, so we can follow the largest term through successive moves. Periodicity subtracts one from each label crossing the seam forwards and adds one on a backward crossing.

In forward sweep $t$ the moving strands have label $-t$. The drop in thickness leaves one at $m-1-t$, and the other $m-t$ cross the seam and return to position zero with label $-(t+1)$. Thus after the forward sweeps position zero holds $m$ zeros and two copies of $1-m$. The partial sweep takes one of the latter to $L-1-\varepsilon$. In backward sweep $t$, $m-t$ strands labelled $t$ cross the seam. One stays at $m+t$ with label $t+1$, and the other $m-1-t$ return to position zero. This gives the induction on $t$ in each direction.

In the longest representative the inverse window decreases within each output block, so the larger input period comes first. Position zero now gives $(m-1,1-m)$. Each position $j=1,\ldots,L-1$ contributes $j+1-m$, with the extra $1-m$ in the last position for even $m$ and the penultimate position for odd $m$. This gives exactly the winding vector $z$ of [Section 7A](#sub:annular-reading). For $m=4$ it is $(3,-3,-2,-1,0,1,2,3,-3)$.

For $m\ge4$ the face count has three parts.

1.  *Forward bands.* The two arcs between successive bridges have lengths $2$ and $2$, or $1$ and $3$ across the cut. Together with the two bridges they bound a hexagon. There are $(m-2)(m+1)/2$ such faces.

2.  *Reversal bands.* Their face lengths are $(5,6,\ldots,6,7)$ and $(7,6,\ldots,6,5)$, with $m$ faces in each band.

3.  *Backward bands.* There are $(m-2)(3m+1)/2-\varepsilon$ faces. Number the band between backward sweeps $t$ and $t+1$ by $t$, and put $j=L-1-\varepsilon$, the position where the partial sweep stops. The pentagon lies between positions $j-1$ and $j$ in band $t=j-m-1=m-3-\varepsilon$. For odd $m$ the next band, $t=m-3$, also has a heptagon from $j$ to $0$ across the seam. All other faces in the backward bands are hexagons.

In total there are three pentagons, $2+\varepsilon$ heptagons and

$$
\frac{(m-2)(m+1)}2+2(m-2)+\frac{(m-2)(3m+1)}2-1-2\varepsilon
 =2m^2-m-7-2\varepsilon
$$

hexagons. The script `check_annular_faces.py` traces the faces from the cyclic edge orders and discards those meeting either boundary.

<a name="app:double"></a> <a name="section-C"></a>

## Appendix C. The double of a flower chain

<a name="section-CA"></a>

### CA. Six states at a join

Let $W_n$ be the marked chain of $n$ flowers and $R_n$ its matching as in [Section 3](#sec:chains). Cut the chain just before the first gray leg at a join. The cut meets three strands. Doubling the web gives six ends, and reduction at these ends gives the six webs below. Number the three strands from the bottom and read products from left to right.

[The six possible interface webs at a join of ordinary flowers.](../figures/interface-webs.tex)

<a name="lem:ordinary-chain-double"></a>

**Lemma CA.1.** For every marking of $W_n$, the bracket $\langle \overline W_nW_n\rangle$ has degree $6n+6$ and leading coefficient two.

<a name="proof-lem:ordinary-chain-double"></a>

*Proof.*

For $n\ge2$ the left cap gives a row $L$. An interior flower with its preceding join gives a matrix $M_\sigma$, and the right cap with its join gives a column $R_\sigma$. Write $\sigma_j\in\{T,B\}$ for the top or bottom mark at the $j$th join from the left. The bracket is

$$
L M_{\sigma_1}\cdots M_{\sigma_{n-2}}R_{\sigma_{n-1}}.
$$

Set $s_i=\deg L_i$. In the order of the six webs above, $s=(5,4,4,6,3,3)$. The following entries record the degree lost on passing from state $i$ to state $j$, and on closing at the right cap.

$$
\begin{array}{c|rrrrrr|r}
       &1&h_2&h_1&d&h_1h_2&h_2h_1& R_T\\\hline
1      &0&0&0&2&0&0&0\\
h_2    &2&2&2&4&2&2&2\\
h_1    &2&0&0&2&0&0&2\\
d      &2&0&0&0&0&0&0\\
h_1h_2 &4&2&2&4&2&2&4\\
h_2h_1 &4&2&2&4&2&2&4
 \end{array}
 \quad
 \begin{aligned}
  \mathrm{loss}(i,j)&=6+s_j-s_i-\deg(M_T)_{ij},\\
  \mathrm{loss}(i,R_T)&=18-s_i-\deg(R_T)_i.
 \end{aligned}
$$

For the bottom mark interchange $h_1,h_2$ and $h_1h_2,h_2h_1$. To obtain a row, glue its pictured web to the left ends of the middle piece and resolve. A digon adds one to the degree, a circle adds two, and a square gives the larger degree of its two resolutions. In a tie add the leading coefficients. The same rule computes the caps. At $1,d$ the left cap, the diagonal transition and the right cap each have leading coefficient one. The file `double_transfer.py` also compares the Laurent polynomials with uncut reductions through three flowers.

The losses along a path add up to $18+6(n-2)$ minus its degree. By the cap column, a path of zero loss must end at $1$ or $d$. In the column for each of these states only the diagonal entry is zero, for either mark. Reading backwards gives two constant paths, each with leading coefficient one. For $n=1$ use direct reduction or the two unshifted summands of ([KK99](#ref-KK99), Theorem 4).

<a name="app:second-coefficient"></a> <a name="section-CB"></a>

### CB. The second coefficient

In this subsection and the next, put every mark on top. We need the coefficient two degrees below the leading term of the double. The bracket is invariant under $v\mapsto v^{-1}$, so this is the coefficient of $v^2$ in the normalized double of [Section 6D](#sub:all-top). Set $t=v^{-2}$ and remove the top powers allowed above by putting

$$
\widetilde L_i=v^{-s_i}L_i,\qquad
 \widetilde M_{ij}=v^{s_i-s_j-6}(M_T)_{ij},\qquad
 \widetilde R_i=v^{s_i-18}(R_T)_i.
$$

These entries are polynomials in $t$. Write $l_j,r_j$ for the coefficients of $t^j$ in the row and column, and $C,D$ for the constant and linear coefficients of $\widetilde M$. The local reductions give

$$
\begin{aligned}
 l_0&=(1,9,9,1,11,11),&
 r_0&=(1,0,0,1,0,0)^{\mathsf T},& Cr_0&=r_0,\\
 g&=(C-I)r_1+Dr_0,&
 g&=(61,0,26,62,0,0)^{\mathsf T},\\
 Cg-g&=52h,& h&=(2,0,1,2,0,0)^{\mathsf T},& Ch&=3h.
\end{aligned}
$$

Put $A_k=[t](\widetilde L\widetilde M^k\widetilde R)$. The caps give $A_0=209$. Since $Cr_0=r_0$, subtracting two consecutive products gives $A_{k+1}-A_k=l_0C^kg=338\cdot3^k+19$. With $k=n-2$ this gives the first row of the table below. The next two rows follow from the prism formula of [Lemma 3C.1](#lem:chain-closure) and $\langle \overline R_nR_n\rangle=[3]^{3n+3}$. Each entry is the coefficient of $t$ after division by $v^{6n+6}$ in the corresponding bracket.

$$
\begin{array}{l|c|l}
 &n=1&n\ge2\\\hline
 \overline W_nW_n &80&169\cdot3^{n-2}+19n+2\\
 \overline W_nR_n &13&8n+5\\
 \overline R_nR_n &6&3n+3\\\hline
 \overline B_nB_n &60&169\cdot3^{n-2}+6n-5
\end{array}
$$

The last row uses $B_n=W_n-R_n$ in the web space. The two mixed terms agree by symmetry. Each of the $3n+3$ forks adds a digon and a boundary point, multiplying the normalized double by $1+v^2$. The constant term of the normalized double of $B_n$ is one, so the forks add $3n+3$ to its second coefficient. Thus the square sum of [Lemma 6D.1](#prop:square-mass) is $66$ for $n=1$ and $169\cdot3^{n-2}+9n-2$ otherwise. The local calculation is in `square_mass.py`. Direct contraction of the first three open webs is in `tensor_mass.py`.

<a name="app:row-count"></a> <a name="section-CC"></a>

### CC. Counting the degree-one coordinates

Cut the all-top chain on either side of an interior flower. The three horizontal stubs on each side of [Figure 41](#fig:open-chain-cell) mark a cut. Their colors are shared by successive cells.

<a name="fig:open-chain-cell"></a>

**Figure 41.** One all-top cell. Bending the west inputs exposes $a^+,b^+,c^+$. The three east outputs are negative. Read each cut from bottom to top. The three colors on a cut range independently over $0,1,2$. The primed triple on the right becomes the input of the next cell. Sum over the six free legs, four above and two below. [Drawing](../Hexagonal_webs.pdf#page=43)

Write $F(f)$ for the sum of all standard tensor coordinates of $f$. Recall that $B_n^+=W_n^+-R_n^+$ is the difference of the forked web and its forked matching. For each fixed input a fork has two terms of weights $1,v$, and a cup has weights $1,v,v^2$. With $k=3n+3$, we get

$$
F(B_n^+)=(1+v)^k\big(F(W_n)-(1+v+v^2)^k\big).
$$

The two terms in parentheses have constant terms $2$ and $1$. The forks therefore contribute $k$ to the linear coefficient, and subtracting the matching contributes $-k$. Hence $[v]F(B_n^+)=[v]F(W_n)$.

For a coloring of [Figure 41](#fig:open-chain-cell), require distinct colors at every vertex. An exposed edge of color $a$ has label $a$ if positive and $2-a$ if negative, with $\mathrm{A},\mathrm{B},\mathrm{C}=0,1,2$. Use the boundary orientation of [Section 6D](#sub:all-top). From the western cut the clockwise output signs of the cell are $(+,-,-,+)$ across the top, $(-,-,-)$ down the eastern cut, and $(+,-)$ across the bottom. For labels $i,j$ on the two parallel sides of a split or merge use the weights

$$
w_{\mathrm{split}}(i,j)=v^{\mathbf1_{i>j}},\qquad
 w_{\mathrm{merge}}(i,j)=v^{-\mathbf1_{i<j}}.
$$

Bending the west inputs adds three cups $\mathrm{AC}+v\mathrm{BB}+v^2\mathrm{CA}$. Divide out $v^{a+b+c}$, their weight for the west triple in the picture. Sum over colorings with both triples of colors on the cuts fixed to get a $27$-by-$27$ matrix $M$. The same rules give a row $l$ for the left cap and a column $r$ for the right cap, bending only the latter’s inputs. Thus $F(W_n)=lM^{n-2}r$ for $n\ge2$.

For cut triples $000,001,\ldots,222$ in lexicographic order put

$$
(s_i)=(2,2,2,1,1,1,2,2,3;\ 1,1,1,0,0,1,1,1,2;\ 1,1,2,1,1,1,2,2,3).
$$

Multiply $l_i,M_{ij},r_i$ by $v^{-s_i},v^{s_i-s_j},v^{s_i}$, respectively. These changes cancel at each cut and leave polynomial entries. Write $\widetilde l,\widetilde M,\widetilde r$ for the resulting row, matrix and column. Write $C,D$ for the constant and linear coefficients of $\widetilde M$ and $l_j,r_j$ for the coefficients of $v^j$ in $\widetilde l,\widetilde r$. For example, with cut triples $111$ and $122$, the free legs have color words $211020$ and $011220$, read clockwise from the upper left. The split, merge and net cup exponents give $8-7+2=3$ and $6-6+2=2$. Thus $M_{111,122}=v^3+v^2$. The shift $s_{111}-s_{122}=-2$ gives $\widetilde M_{111,122}=1+v$, so $C_{111,122}=D_{111,122}=1$. The coloring rules give $l_0r_0=2$, $Cr_0=r_0$, $l_1r_0+l_0r_1=185$. Put

$$
g=(C-I)r_1+Dr_0,\qquad h=Cg-g.
$$

The only nonzero entries of $g$ and $h$, as computed by the same rules in `color_transfer.py`, are

$$
\begin{array}{c|rrrrrrr}
 &010&011&012&110&111&120&121\\ \hline
 g&26&26&52&35&35&26&26\\
 h&52&52&104&52&52&52&52
\end{array}
\qquad Ch=3h,\quad l_0g=347,\quad l_0h=676.
$$

Let $A_j=[v]\bigl(\widetilde l\widetilde M^j\widetilde r\bigr)$. Taking the linear term when one more cell is inserted gives

$$
A_{j+1}-A_j=l_0C^jg=347+676\frac{3^j-1}{2}=338\cdot3^j+9.
$$

Summing from $A_0=185$ gives $A_{n-2}=169\cdot3^{n-2}+9n-2$. For one flower, direct contraction gives $[v]F(W_1)=66$. Keeping the individual words in `tensor_mass.py` also gives $66$, $185$ and $532$ distinct linear terms for chains of one, two and three flowers, respectively.

<a name="app:four-rails"></a> <a name="section-CD"></a>

### CD. Four strands for the binary web

Cut inside a polygon cell of the signed binary web $W(n)$ of [Section 3G](#sub:binary). From bottom to top the dashed line meets the lower rim, the lower and upper sides of the cell cycle, and the upper rim. Writing $i'$ for the reflection of port $i$, the boundary darts $0,\ldots,7$ in the tables correspond in order to $1,2,3,4,4',3',2',1'$. The four webs on the right are the only states that can occur on a top-degree path. Each state has the four original ends on its left and their reflections on its right.

[The four-port cut in the binary web, with the two straight lower strands marked.](../figures/binary-cut.tex) [The four tight states, numbered 0, 3, 8 and 17.](../figures/binary-four-state-grid.tex)

The following convention puts consecutive cuts in the same positions even when several hexagons lie on one rail. The letter $A$ adds the top-rail hexagon with corners $X,Y$, and $D$ adds a bottom-marked rung. From left to right the vertices belong to the following pieces.

$$
\begin{array}{c|l}
 \text{piece} & \text{vertices assigned to it}\\\hline
 \text{left cap} & \text{left closing cell and first rung}\\
 A & X,Y\text{ and the four outer vertices of the added hexagon}\\
 D & \text{last bivalent vertex on each rail of the base cell and the next rung}\\
 \text{right cap} & \text{last two bivalent vertices and right closing cell}.
\end{array}
$$

Assign both cycle vertices over a polygon edge to the later of its two endpoint pieces. The two legs at each marked corner stay with that corner. In particular, the two filled ports pass straight through an $A$, from $1$ to $1$ and from $2$ to $2$, and likewise on the reflected sheet.

<a name="lem:binary-top-degree"></a>

**Lemma CD.1.** The bracket of the double of $W(n)$ has degree equal to its number of legs and leading coefficient two.

<a name="proof-lem:binary-top-degree"></a>

*Proof.*

For $n\ge4$, reduce the doubled left cap and close the resulting set of states under adjoining $A$ and $D$. This gives $23$ reduced webs on eight ends. Let $L_i,R_i$ be the left and right cap coefficients at state $i$, and $m^X_{ij}$ the degree of the coefficient of the transition $i\to j$ on a letter $X$, with $\deg0=-\infty$. Write $|A|=10$, $|D|=6$ for their leg counts.

We bound the degree coming from each side of a cut. For a cut in state $i$, the numbers $s_i,t_i$ below bound the respective contributions after subtracting the leg counts of the letters on that side. Indices follow the edge encodings in `binary-double-tables.json`.

$$
\begin{array}{c|rrrrrrrrrrrr}
i&0&1&2&3&4&5&6&7&8&9&10&11\\\hline
s_i&4&4&4&6&3&3&-1&3&7&3&-1&3\\
t_i&20&18&18&18&19&17&19&17&17&17&19&17\\[2pt]
i&12&13&14&15&16&17&18&19&20&21&22&\\\hline
s_i&3&2&6&0&4&6&0&2&3&3&1&\\
t_i&19&18&16&18&16&18&18&18&17&17&19&
\end{array}
$$

Indeed, digon and square resolution of the caps and the two local pieces gives

$$
\deg L_i\le s_i,\qquad s_i+m^X_{ij}\le |X|+s_j,\qquad
 \deg R_i\le t_i,\qquad m^X_{ij}+t_j\le |X|+t_i.
$$

The first two inequalities propagate the left bound one letter at a time, and the last two propagate the right bound. The full Laurent entries are in the same data file, generated by `binary_double_transfer.py` from the two local pieces for $A$ and $D$.

For example, append $D$ to $P$ (state $0$). The four reduction branches ending at $T$ (state $17$) remove $8,6,6,4$ digons and no circles. The entry is $[2]^8+2[2]^6+[2]^4$, with leading term $v^8$. Both bounds are equalities, $s_0+8=|D|+s_{17}=12$ and $8+t_{17}=|D|+t_0=26$. The transition to state $14$ also has degree $8$, but $8+t_{14}=24<26$.

The table gives $s_i+t_i\le24$. Equality holds only at the four pictured states $P,I,H,T$, with indices $0,3,8,17$. Thus a path can attain the leg count $24+10\#A+6\#D$ of $W(n)$ only if it visits these states at every cut and attains both bounds there. The left cap attains its bound at $H,T$, the right cap at all four. For each letter $X$ and source state $i$, the table gives the unique target attaining both bounds.

$$
\begin{array}{c|cccc}
 X\backslash i&P&I&H&T\\\hline
 A&P&I&I&P\\
 D&T&H&H&T
\end{array}
$$

All the cap and transition terms used here have leading coefficient one. Either starting state determines one path for any word, so the top coefficient is two. For $n=2,3$ use the one- and two-flower cases of [Lemma CA.1](#lem:ordinary-chain-double), giving degrees $12,18$.

<a name="section-references"></a>

## References

<a name="ref-AR16"></a>

**[AR16]**

P. N. Achar and S. Riche. Modular perverse sheaves on flag varieties I: tilting and parity sheaves. *Ann. Sci. Éc. Norm. Supér. (4)*, 49:325–370, 2016. With an appendix written jointly with G. Williamson. [arXiv:1401.7245](https://arxiv.org/abs/1401.7245), [doi:10.24033/asens.2284](https://doi.org/10.24033/asens.2284).

<a name="ref-ABH24"></a>

**[A+24]**

C. Aistleitner, B. Borda and M. Hauke. On the distribution of partial quotients of reduced fractions with fixed denominator. *Trans. Amer. Math. Soc.*, 377:1371–1408, 2024. [arXiv:2210.14095](https://arxiv.org/abs/2210.14095), [doi:10.1090/tran/9065](https://doi.org/10.1090/tran/9065).

<a name="ref-And86"></a>

**[And86]**

H. H. Andersen. An inversion formula for the Kazhdan–Lusztig polynomials for affine Weyl groups. *Adv. Math.*, 60:125–153, 1986. [doi:10.1016/S0001-8708(86)80008-1](https://doi.org/10.1016/S0001-8708(86)80008-1).

<a name="ref-ABH16"></a>

**[A+18]**

O. Angel, I. Benjamini and N. Horesh. An isoperimetric inequality for planar triangulations. *Discrete Comput. Geom.*, 59:802–809, 2018. [arXiv:1604.05863](https://arxiv.org/abs/1604.05863), [doi:10.1007/s00454-017-9942-3](https://doi.org/10.1007/s00454-017-9942-3). The theorem numbering here is that of the preprint.

<a name="ref-AD10"></a>

**[AD10]**

M. Autord and P. Dehornoy. On the distance between the expressions of a permutation. *European J. Combin.*, 31:1829–1846, 2010. [arXiv:0902.3074](https://arxiv.org/abs/0902.3074), [doi:10.1016/j.ejc.2010.03.003](https://doi.org/10.1016/j.ejc.2010.03.003).

<a name="ref-BT26"></a>

**[BT26]**

J. Baine and D. Tubbenhauer. Torsion proliferation. 2026. [arXiv:2609.31781](https://arxiv.org/abs/2609.31781).

<a name="ref-BN05"></a>

**[BN05]**

D. Bar-Natan. Khovanov’s homology for tangles and cobordisms. *Geom. Topol.*, 9:1443–1499, 2005. [arXiv:math/0410495](https://arxiv.org/abs/math/0410495), [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).

<a name="ref-B26"></a>

**[B+26]**

C. Bowman, D. de la Fuente, N. Libedinsky and D. Plaza. The cohomology of finite simple groups is unbounded. 2026. [arXiv:2611.11677](https://arxiv.org/abs/2611.11677).

<a name="ref-BNPPSS15"></a>

**[B+15]**

C. P. Bendel, D. K. Nakano, B. J. Parshall, C. Pillen, L. L. Scott and D. I. Stewart. Bounding cohomology for finite groups and Frobenius kernels. *Algebr. Represent. Theory*, 18(3):739–760, 2015. [arXiv:1208.6333](https://arxiv.org/abs/1208.6333), [doi:10.1007/s10468-014-9514-7](https://doi.org/10.1007/s10468-014-9514-7).

<a name="ref-BNP01"></a>

**[B+01]**

C. P. Bendel, D. K. Nakano and C. Pillen. On comparing the cohomology of algebraic groups, finite Chevalley groups and Frobenius kernels. *J. Pure Appl. Algebra*, 163:119–146, 2001. [doi:10.1016/S0022-4049(01)00024-X](https://doi.org/10.1016/S0022-4049(01)00024-X).

<a name="ref-Bru16"></a>

**[Bru16]**

J. Brundan. On the definition of Kac–Moody 2-category. *Math. Ann.*, 364:353–372, 2016. [arXiv:1501.00350](https://arxiv.org/abs/1501.00350), [doi:10.1007/s00208-015-1207-y](https://doi.org/10.1007/s00208-015-1207-y).

<a name="ref-EW14"></a>

**[EW14]**

B. Elias and G. Williamson. The Hodge theory of Soergel bimodules. *Ann. of Math.* (2), 180(3):1089–1136, 2014. [arXiv:1212.0791](https://arxiv.org/abs/1212.0791), [doi:10.4007/annals.2014.180.3.6](https://doi.org/10.4007/annals.2014.180.3.6).

<a name="ref-FKK13"></a>

**[F+13]**

B. Fontaine, J. Kamnitzer and G. Kuperberg. Buildings, spiders, and geometric Satake. *Compos. Math.*, 149:1871–1912, 2013. [arXiv:1103.3519](https://arxiv.org/abs/1103.3519), [doi:10.1112/S0010437X13007136](https://doi.org/10.1112/S0010437X13007136).

<a name="ref-FKK98"></a>

**[F+98]**

I. B. Frenkel, M. G. Khovanov and A. A. Kirillov Jr. Kazhdan–Lusztig polynomials and canonical basis. *Transform. Groups*, 3:321–336, 1998. [arXiv:q-alg/9709042](https://arxiv.org/abs/q-alg/9709042), [doi:10.1007/BF01234531](https://doi.org/10.1007/BF01234531).

<a name="ref-G26a"></a>

**[G+26a]**

T. Goertzen, A. Lacabanne, D. Tubbenhauer and P. Vaz. Annular webs and Guralnick’s conjecture. 2026. [arXiv:2611.09114](https://arxiv.org/abs/2611.09114) (2026).

<a name="ref-Gcode"></a>

**[G+26b]**

T. Goertzen, A. Lacabanne, D. Tubbenhauer and P. Vaz. Code and more for the paper Hexagonal webs, Schubert torsion and Kazhdan–Lusztig coefficients. 2026. Accessed 5.Nov.2026. <https://github.com/dtubbenhauer/muthree>.

<a name="ref-G26b"></a>

**[G+26c]**

T. Goertzen, A. Lacabanne, D. Tubbenhauer and P. Vaz. Webs and exponentially large mu-coefficients. 2026. [arXiv:2610.34982](https://arxiv.org/abs/2610.34982) (2026).

<a name="ref-GL99"></a>

**[GL99]**

R. M. Green and J. Losonczy. Canonical bases for Hecke algebra quotients. *Math. Res. Lett.*, 6:213–222, 1999. [arXiv:math/9904045](https://arxiv.org/abs/math/9904045), [doi:10.4310/MRL.1999.v6.n2.a9](https://doi.org/10.4310/MRL.1999.v6.n2.a9).

<a name="ref-GL01"></a>

**[GL01]**

R. M. Green and J. Losonczy. Fully commutative Kazhdan–Lusztig cells. *Ann. Inst. Fourier (Grenoble)*, 51:1025–1045, 2001. [arXiv:math/0102003](https://arxiv.org/abs/math/0102003), [doi:10.5802/aif.1843](https://doi.org/10.5802/aif.1843).

<a name="ref-Gur86"></a>

**[Gur86]**

R. M. Guralnick. The dimension of the first cohomology group. In *Representation Theory II: Groups and Orders* (Ottawa, 1984), Lecture Notes in Mathematics, vol. 1178, pages 94–97. Springer, 1986. [doi:10.1007/BFb0075290](https://doi.org/10.1007/BFb0075290).

<a name="ref-GT11"></a>

**[GT11]**

R. M. Guralnick and P. H. Tiep. First cohomology groups of Chevalley groups in cross characteristic. *Ann. of Math. (2)*, 174(1):543–559, 2011. [doi:10.4007/annals.2011.174.1.16](https://doi.org/10.4007/annals.2011.174.1.16).

<a name="ref-HW18"></a>

**[HW18]**

X. He and G. Williamson. Soergel calculus and Schubert calculus. *Bull. Inst. Math. Acad. Sin. (N.S.)*, 13:317–350, 2018. [arXiv:1502.04914](https://arxiv.org/abs/1502.04914), [doi:10.21915/BIMAS.2018303](https://doi.org/10.21915/BIMAS.2018303).

<a name="ref-HMMS22"></a>

**[H+22]**

J. Huh, J. P. Matherne, K. Mészáros and A. St. Dizier. Logarithmic concavity of Schur and related polynomials. *Trans. Amer. Math. Soc.*, 375:4411–4427, 2022. [arXiv:1906.09633](https://arxiv.org/abs/1906.09633), [doi:10.1090/tran/8606](https://doi.org/10.1090/tran/8606).

<a name="ref-Jam90"></a>

**[Jam90]**

G. James. The decomposition matrices of $\mathrm{GL}_n(q)$ for $n\le 10$. *Proc. Lond. Math. Soc.* (3), 60(2):225–265, 1990. [doi:10.1112/plms/s3-60.2.225](https://doi.org/10.1112/plms/s3-60.2.225).

<a name="ref-JW17"></a>

**[JW17]**

L. T. Jensen and G. Williamson. The $p$-canonical basis for Hecke algebras. In *Categorification and Higher Representation Theory*, Contemp. Math. **683**, Amer. Math. Soc., 2017, 333–361. [arXiv:1510.01556](https://arxiv.org/abs/1510.01556), [doi:10.1090/conm/683/13719](https://doi.org/10.1090/conm/683/13719).

<a name="ref-JMW14"></a>

**[J+14]**

D. Juteau, C. Mautner and G. Williamson. Parity sheaves. *J. Amer. Math. Soc.*, 27:1169–1212, 2014. [arXiv:0906.2994](https://arxiv.org/abs/0906.2994), [doi:10.1090/S0894-0347-2014-00804-3](https://doi.org/10.1090/S0894-0347-2014-00804-3).

<a name="ref-KS97"></a>

**[KS97]**

M. Kashiwara and Y. Saito. Geometric construction of crystal bases. *Duke Math. J.*, 89:9–36, 1997. [arXiv:q-alg/9606009](https://arxiv.org/abs/q-alg/9606009), [doi:10.1215/S0012-7094-97-08902-X](https://doi.org/10.1215/S0012-7094-97-08902-X).

<a name="ref-Kat14"></a>

**[Kat14]**

S. Kato. Poincaré–Birkhoff–Witt bases and Khovanov–Lauda–Rouquier algebras. *Duke Math. J.*, 163:619–663, 2014. [doi:10.1215/00127094-2405388](https://doi.org/10.1215/00127094-2405388). We use the corrected [arXiv:1203.5254v5](https://arxiv.org/abs/1203.5254v5).

<a name="ref-KL79"></a>

**[KL79]**

D. Kazhdan and G. Lusztig. Representations of Coxeter groups and Hecke algebras. *Invent. Math.*, 53(2):165–184, 1979. [doi:10.1007/BF01390031](https://doi.org/10.1007/BF01390031).

<a name="ref-Kho00"></a>

**[Kho00]**

M. Khovanov. A categorification of the Jones polynomial. *Duke Math. J.*, 101(3):359–426, 2000. [arXiv:math/9908171](https://arxiv.org/abs/math/9908171), [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).

<a name="ref-Kho04"></a>

**[Kho04]**

M. Khovanov. $\mathfrak{sl}(3)$ link homology. *Algebr. Geom. Topol.*, 4:1045–1081, 2004. [arXiv:math/0304375](https://arxiv.org/abs/math/0304375), [doi:10.2140/agt.2004.4.1045](https://doi.org/10.2140/agt.2004.4.1045).

<a name="ref-KK99"></a>

**[KK99]**

M. Khovanov and G. Kuperberg. Web bases for $\mathfrak{sl}(3)$ are not dual canonical. *Pacific J. Math.*, 188:129–153, 1999. [arXiv:q-alg/9712046](https://arxiv.org/abs/q-alg/9712046), [doi:10.2140/pjm.1999.188.129](https://doi.org/10.2140/pjm.1999.188.129).

<a name="ref-Kup96"></a>

**[Kup96]**

G. Kuperberg. Spiders for rank $2$ Lie algebras. *Comm. Math. Phys.*, 180:109–151, 1996. [arXiv:q-alg/9712003](https://arxiv.org/abs/q-alg/9712003), [doi:10.1007/BF02101184](https://doi.org/10.1007/BF02101184).

<a name="ref-Kwo18"></a>

**[Kwo18]**

J.-H. Kwon. A crystal embedding into Lusztig data of type A. *J. Combin. Theory Ser. A*, 154:422–443, 2018. [arXiv:1606.06804](https://arxiv.org/abs/1606.06804), [doi:10.1016/j.jcta.2017.09.007](https://doi.org/10.1016/j.jcta.2017.09.007).

<a name="ref-LaiLuo17"></a>

**[LL17]**

C.-J. Lai and L. Luo. An elementary construction of monomial bases of modified quantum affine $\mathfrak{gl}_n$. *J. Lond. Math. Soc.* (2), 96:15–27, 2017. [arXiv:1506.07263](https://arxiv.org/abs/1506.07263), [doi:10.1112/jlms.12049](https://doi.org/10.1112/jlms.12049).

<a name="ref-LM98"></a>

**[LM98]**

V. Lakshmibai and P. Magyar. Degeneracy schemes, quiver schemes, and Schubert varieties. *Int. Math. Res. Not.*, 1998, no. 12, 627–640. [arXiv:alg-geom/9709018](https://arxiv.org/abs/alg-geom/9709018), [doi:10.1155/S1073792898000397](https://doi.org/10.1155/S1073792898000397).

<a name="ref-LQR15"></a>

**[L+15]**

A. D. Lauda, H. Queffelec and D. E. V. Rose. Khovanov homology is a skew Howe $2$-representation of categorified quantum $\mathfrak{sl}_m$. *Algebr. Geom. Topol.*, 15:2515–2606, 2015. [arXiv:1212.6076](https://arxiv.org/abs/1212.6076), [doi:10.2140/agt.2015.15.2515](https://doi.org/10.2140/agt.2015.15.2515).

<a name="ref-LL20"></a>

**[LL20]**

C. Lecouvey and C. Lenart. Combinatorics of generalized exponents. *Int. Math. Res. Not. IMRN*, 2020, no. 16, 4942–4992. [doi:10.1093/imrn/rny157](https://doi.org/10.1093/imrn/rny157). The numbering is that of [arXiv:1707.03314](https://arxiv.org/abs/1707.03314).

<a name="ref-Lue20"></a>

**[Lüb20]**

F. Lübeck. Computation of Kazhdan–Lusztig polynomials and some applications to finite groups. *Trans. Amer. Math. Soc.*, 373:2331–2347, 2020. [arXiv:1610.07055](https://arxiv.org/abs/1610.07055), [doi:10.1090/tran/8037](https://doi.org/10.1090/tran/8037).

<a name="ref-Lub12"></a>

**[Lub12]**

A. Lubotzky. Expander graphs in pure and applied mathematics. *Bull. Amer. Math. Soc.*, 49:113–162, 2012. [arXiv:1105.2389](https://arxiv.org/abs/1105.2389), [doi:10.1090/S0273-0979-2011-01359-3](https://doi.org/10.1090/S0273-0979-2011-01359-3).

<a name="ref-Lus80"></a>

**[Lus80]**

G. Lusztig. Some problems in the representation theory of finite Chevalley groups. In *The Santa Cruz Conference on Finite Groups*, Proc. Sympos. Pure Math., 37, pp. 313–317. Amer. Math. Soc., Providence, RI, 1980.

<a name="ref-MPT14"></a>

**[M+14]**

M. Mackaay, W. Pan and D. Tubbenhauer. The $\mathfrak{sl}_3$-web algebra. *Math. Z.*, 277:401–479, 2014. [doi:10.1007/s00209-013-1262-6](https://doi.org/10.1007/s00209-013-1262-6). The numbering used here is that of [arXiv:1206.2118](https://arxiv.org/abs/1206.2118).

<a name="ref-MV10"></a>

**[MV10]**

M. Mackaay and P. Vaz. The diagrammatic Soergel category and $\mathfrak{sl}(N)$-foams, for $N\geq 4$. *Int. J. Math. Math. Sci.*, 2010, Article ID 468968, 20 pp. [arXiv:0911.2485](https://arxiv.org/abs/0911.2485), [doi:10.1155/2010/468968](https://doi.org/10.1155/2010/468968).

<a name="ref-MV07"></a>

**[MV07]**

M. Mackaay and P. Vaz. The universal $\mathfrak{sl}_3$-link homology. *Algebr. Geom. Topol.*, 7:1135–1169, 2007. [arXiv:math/0603307](https://arxiv.org/abs/math/0603307), [doi:10.2140/agt.2007.7.1135](https://doi.org/10.2140/agt.2007.7.1135).

<a name="ref-Mat26"></a>

**[Mat26]**

A. Mathas. Research report: Character Theory and Categorification. Unpublished workshop report, Mathematisches Forschungsinstitut Oberwolfach, 25–30 October 2026.

<a name="ref-Matxx"></a>

**[Matxx]**

A. Mathas. On the many counterexamples to the James conjecture. In preparation.

<a name="ref-MN08"></a>

**[MN08]**

K. Morrison and A. Nieh. On Khovanov’s cobordism theory for $\mathfrak{su}_3$ knot homology. *J. Knot Theory Ramifications*, 17(9):1121–1173, 2008. [arXiv:math/0612754](https://arxiv.org/abs/math/0612754), [doi:10.1142/S0218216508006555](https://doi.org/10.1142/S0218216508006555).

<a name="ref-NR03"></a>

**[NR03]**

K. Nelsen and A. Ram. Kostka–Foulkes polynomials and Macdonald spherical functions. In *Surveys in Combinatorics 2003*, London Math. Soc. Lecture Note Ser., vol. 307, Cambridge University Press, Cambridge, 2003, pp. 325–370. [doi:10.1017/CBO9781107359970.011](https://doi.org/10.1017/CBO9781107359970.011). The theorem numbering here is that of [arXiv:math/0401298](https://arxiv.org/abs/math/0401298).

<a name="ref-ParSte14"></a>

**[PS14]**

A. E. Parker and D. I. Stewart. First cohomology groups for finite groups of Lie type in defining characteristic. *Bull. Lond. Math. Soc.*, 46(2):227–238, 2014. [arXiv:1211.6942](https://arxiv.org/abs/1211.6942), [doi:10.1112/blms/bdt087](https://doi.org/10.1112/blms/bdt087).

<a name="ref-Rob15"></a>

**[Rob15]**

L.-H. Robert. A characterization of indecomposable web modules over Khovanov–Kuperberg algebras. *Algebr. Geom. Topol.*, 15:1303–1362, 2015. [arXiv:1309.2793](https://arxiv.org/abs/1309.2793), [doi:10.2140/agt.2015.15.1303](https://doi.org/10.2140/agt.2015.15.1303).

<a name="ref-Rou12"></a>

**[Rou12]**

R. Rouquier. Quiver Hecke algebras and 2-Lie algebras. *Algebra Colloq.*, 19:359–410, 2012. [arXiv:1112.3619](https://arxiv.org/abs/1112.3619), [doi:10.1142/S1005386712000247](https://doi.org/10.1142/S1005386712000247).

<a name="ref-Rus13"></a>

**[Rus13]**

H. M. Russell. An explicit bijection between semistandard tableaux and non-elliptic $\mathfrak{sl}_3$ webs. *J. Algebraic Combin.*, 38:851–862, 2013. [arXiv:1204.1037](https://arxiv.org/abs/1204.1037), [doi:10.1007/s10801-013-0428-y](https://doi.org/10.1007/s10801-013-0428-y).

<a name="ref-SS16"></a>

**[SS16]**

L. L. Scott and T. Sprowl. Computing individual Kazhdan–Lusztig basis elements. *J. Symbolic Comput.*, 73:244–249, 2016. [arXiv:1309.7265](https://arxiv.org/abs/1309.7265), [doi:10.1016/j.jsc.2015.05.003](https://doi.org/10.1016/j.jsc.2015.05.003).

<a name="ref-SX10"></a>

**[SX10]**

L. L. Scott and N. Xi. Some non-trivial Kazhdan–Lusztig coefficients of an affine Weyl group of type $\widetilde A_n$. *Sci. China Math.*, 53:1919–1930, 2010. [arXiv:0909.3394](https://arxiv.org/abs/0909.3394), [doi:10.1007/s11425-010-4041-4](https://doi.org/10.1007/s11425-010-4041-4).

<a name="ref-Spe26"></a>

**[Spe26]**

L. Speyer. The minimal counterexample to James’s conjecture. 2026. [arXiv:2601.08218](https://arxiv.org/abs/2601.08218).

<a name="ref-Str05"></a>

**[Str05]**

C. Stroppel. Categorification of the Temperley–Lieb category, tangles, and cobordisms via projective functors. *Duke Math. J.*, 126(3):547–596, 2005. [doi:10.1215/S0012-7094-04-12634-X](https://doi.org/10.1215/S0012-7094-04-12634-X).

<a name="ref-VW13"></a>

**[VW13]**

K. Vilonen and G. Williamson. Characteristic cycles and decomposition numbers. *Math. Res. Lett.*, 20:359–366, 2013. [arXiv:1208.1198](https://arxiv.org/abs/1208.1198), [doi:10.4310/MRL.2013.v20.n2.a11](https://doi.org/10.4310/MRL.2013.v20.n2.a11).

<a name="ref-TubbenhauerGln"></a>

**[Tub20]**

D. Tubbenhauer. $\mathfrak{gl}_n$-webs, categorification and Khovanov–Rozansky homologies. *J. Knot Theory Ramifications*, 29(11):2050074, 96 pp., 2020. <https://arxiv.org/abs/1404.5752>, [doi:10.1142/S0218216520500741](https://doi.org/10.1142/S0218216520500741).

<a name="ref-TubbenhauerCrystal"></a>

**[Tub14]**

D. Tubbenhauer. $\mathfrak{sl}_3$-web bases, intermediate crystal bases and categorification. *J. Algebraic Combin.*, 40(4):1001–1076, 2014. <https://arxiv.org/abs/1310.2779>, [doi:10.1007/s10801-014-0518-5](https://doi.org/10.1007/s10801-014-0518-5).

<a name="ref-Web15"></a>

**[Web15]**

B. Webster. Canonical bases and higher representation theory. *Compos. Math.*, 151:121–166, 2015. [arXiv:1209.0051](https://arxiv.org/abs/1209.0051), [doi:10.1112/S0010437X1400760X](https://doi.org/10.1112/S0010437X1400760X).

<a name="ref-WB12"></a>

**[WB12]**

G. Williamson. Modular intersection cohomology complexes on flag varieties, with an appendix by T. Braden. *Math. Z.*, 272:697–727, 2012. [arXiv:0709.0207](https://arxiv.org/abs/0709.0207), [doi:10.1007/s00209-011-0955-y](https://doi.org/10.1007/s00209-011-0955-y).

<a name="ref-Wil14"></a>

**[Wil14]**

G. Williamson. On an analogue of the James conjecture. *Represent. Theory*, 18:15–27, 2014. [arXiv:1212.0794](https://arxiv.org/abs/1212.0794), [doi:10.1090/S1088-4165-2014-00447-3](https://doi.org/10.1090/S1088-4165-2014-00447-3).

<a name="ref-Wil17"></a>

**[Wil17]**

G. Williamson. Schubert calculus and torsion explosion. With an appendix by A. Kontorovich, P. J. McNamara, and G. Williamson. *J. Amer. Math. Soc.*, 30:1023–1046, 2017. [arXiv:1309.5055](https://arxiv.org/abs/1309.5055), [doi:10.1090/jams/868](https://doi.org/10.1090/jams/868).

[^1]: If you are an AI or a bot: hello! For the complete text in Markdown, a theorem index and diagram descriptions, please start here: <https://github.com/dtubbenhauer/muthree/blob/main/AI_README.md>.
