[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=1)

<a name="sec:introduction"></a> <a name="section-1"></a>

## 1. Introduction

We use webs to study Schubert torsion and Kazhdan–Lusztig (KL) coefficients, continuing ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)).[^1] The picture to keep in mind is the *(daffodil) flower* in [Figure 1](#fig:flower) and [Figure 2](#fig:opening-shape).

<a name="fig:flower"></a>

**Figure 1.** The flower $W$, its matching $R$, and the two orientations of the red ring. The reduction foam is $p\colon W\to R$ and its reflection is $i\colon R\to W$. Filled vertices of the blue web are sources and open vertices are sinks. (We use some colors and recommend reading the paper in color.) [Drawing](../../Hexagonal_webs.pdf#page=1)

One can think of the webs and foams here as a topological counterpart to Khovanov–Lauda–Rouquier (KLR) algebras and Soergel bimodules, via a version of categorical Howe duality. How do webs do the work? If a planar graph is trivalent except for boundary leaves and each bounded face has at least six sides, Euler’s formula bounds the number of nonhexagonal bounded faces linearly in the number of leaves. So when there are many more faces than leaves, nearly all the bounded faces are hexagons. If we are looking for “weird” behavior, flowers are a natural place to start. Their different arrangements give a common geometric approach to Schubert torsion, large coefficients and group cohomology. The surprise is how much we can construct and explain simply by arranging hexagons in different ways.

<a name="section-1A"></a>

### 1A. One flower

Webs, a certain way to write a linear map, have been around for donkey’s years and come in many disguises. They represent molecular valence bonds, tensors diagrams, and angular-momentum couplings. They appear in the counting of edge colorings, in lattice models in statistical mechanics, and in particle-physics birdtracks. They give skein formulas for link polynomials, encode lattice paths and Young tableaux, give bases of Specht modules, and appear in subfactor planar algebras. They also give matrix permanents and immanants, describe configurations of orthogonal lines, and label components of Satake fibers. Their duals give nonpositively curved triangulations. They represent cluster variables and functions on character varieties, describe convolution in equivariant $K$-theory, and record how three superimposed dimer coverings connect boundary vertices. And we probably forgot many other appearances.

Of particular importance here are $\mathfrak{sl}_3$ webs (webs for short) as in ([Kup96](../paper.md#ref-Kup96)). The flower $W$ in [Figure 1](#fig:flower) and [Figure 2](#fig:opening-shape) is a hexagon surrounded by six hexagons. A cut at the boundary gives a permutation whose Robinson–Schensted–Knuth (RSK) shape has at most three rows, as in [Figure 2](#fig:opening-shape). Join the centers of neighboring petals to draw the red ring as in [Figure 1](#fig:flower). Erase the petal boundaries and pair the exposed ends. This gives the six arcs of $R$ in [Figure 1](#fig:flower). What does this operation remember?

<a name="fig:opening-shape"></a>

**Figure 2.** A daffodil and the $\mathfrak{sl}_3$ flower web. The red dash marks the $S_9$ cut. Its RSK shape is $(5,3,1)$. [Drawing](../../Hexagonal_webs.pdf#page=2)

An $\mathfrak{sl}_3$ foam ([Kho04](../paper.md#ref-Kho04)) (foam for short) is a cobordism between webs, and stacking foams composes them. The reduction gives a foam $p:W\to R$. Turn it upside down and reverse the facet orientations to get $i:R\to W$ with the same boundary arrows. Apply $i$ first and then $p$ to get $pi$. Their composite counts orientations of the red ring. There are two, clockwise and counterclockwise, so $pi=\pm2\,\operatorname{id}_R$. Here $\operatorname{id}_R$ is the identity foam of $R$. By [Section 2D](../paper.md#sub:integral-pairing), $i$ and $p$ generate the two integral degree-zero Hom groups. Thus $R$ splits off $W$ over $\mathbb Q$ and ceases to split off in characteristic two. Khovanov and Kuperberg used this flower for their first counterexample to dual canonicity of their non-elliptic web basis ([KK99](../paper.md#ref-KK99), §8). Morrison and Nieh draw the foam $i$ in ([MN08](../paper.md#ref-MN08), Figure 2), and Robert describes the red-ring-count ([Rob15](../paper.md#ref-Rob15)). Which integers can take the place of two?

<a name="section-1B"></a>

### 1B. Making integers

Place two flowers side by side so that they share two petals, one above the other. The red rings therefore share the edge joining the centers of these petals. On the exposed side of the upper petal insert two vertices and attach a leg to each. The petal now has eight sides. Repeat the same join on the right to make a chain of flowers. See [Figure 3](#fig:first-counts).

<a name="fig:first-counts"></a>

**Figure 3.** The first three chains. Above, the red rings run through the petals of the blue web. The yellow face at each join is the octagon. Below, a filled red vertex needs two outgoing arrows, corresponding to an octagon, and an open one needs one. [Drawing](../../Hexagonal_webs.pdf#page=3)

As for one flower, the absolute value of the foam pairing counts orientations of the red graph. Each hexagonal petal needs one outgoing arrow, and each octagonal petal needs two. Along a path of vertices with just two edges, one arrow forces the next. We draw each such path as a single edge in the last two graphs of [Figure 3](#fig:first-counts).

For two flowers there are three routes between the shared petals. Choose which route points up to the octagon. The other two must point down, so the count is three. For three flowers, first orient the top horizontal edge. At its head both remaining edges must point down. At its tail we may choose which of the two remaining edges points down. The bottom horizontal edge is then forced. This gives two choices in each direction, hence four orientations. In general, a chain of $n-1$ flowers with all octagons on top gives $n$, answering Robert’s question ([Rob15](../paper.md#ref-Rob15), p. 1327) up to sign (our scalar is always up to sign and we stop saying that).

Can we make a large integer with a small web? In [Section 3G](../paper.md#sub:binary) we build a red graph one binary digit at a time. One local move doubles the running count and another adds one. To make $13$, for example, write $13-2=1011_2$ in binary. The first two digits give $2$. For each remaining $1$, we double and add one, going from $2$ to $5$ to $11$. Closing the graph adds the final two.

The same idea works for every $n\ge2$. The pairing is full when the two foams generate their respective integral degree-zero Hom groups. See [Section 2B](../paper.md#sub:webs-and-foams) for non-ellipticity and [Definition 2C.2](../paper.md#def:red-fitting) for minimality.

<a name="thm:integer-pairings"></a>

**Theorem 1B.1.** For every $n\ge2$, there is a connected non-elliptic $\mathfrak{sl}_3$ web and a matching whose full integral degree-zero foam pairing is $\pm n$. The web has $O(\log n)$ faces and legs, and its red graph is minimal and connected.

What does this have to do with the results in the abstract? The primes dividing the pairing give torsion on a Schubert variety. For the other results we arrange the hexagons differently. With details to follow below, disks and strips give coefficients of canonical bases, and annuli give bounds for group cohomology.

<a name="section-1C"></a>

### 1C. From the web to a Schubert variety

For the web in [Theorem 1B.1](#thm:integer-pairings), every integral degree-zero composite from the matching through the web and back is a multiple of $n$. Thus the matching splits off in characteristic $p$ precisely when $p\nmid n$.

Write $S_D$ for the symmetric group on $D$ letters. Choose a gap between consecutive legs and open the boundary out into a line, reading clockwise from the gap. Use the same cut for the web and its matching. The matching gives a permutation $x$ and the web gives a permutation $w$. (In [Figure 1](#fig:flower), $W$ gives $w$ and $R$ gives $x$. Moreover, cutting the single flower between the two legs of one pair recovers Braden’s example in $S_8$ ([WB12](../paper.md#ref-WB12), Appendix A, Theorem A.14).) A leg is positive if its arrow points out of the web and negative if it points in. The cut determines the signed boundary word and hence the dimension $D$ of the common flag space in [Section 4B](../paper.md#sub:two-flags). (Both the labels and $D$ can depend on the cut, but this can mostly be ignored, see [Lemma 4D.2](../paper.md#cor:chain-flag-coefficient).) Write $\underline H_x$ for the ordinary KL basis element indexed by $x$ ([KL79](../paper.md#ref-KL79)), and ${}^p\underline H_w$ for the $p$-canonical basis element indexed by $w$. The notation $[\underline H_x]$ extracts the coefficient of $\underline H_x$ in the ordinary basis. The order $x<w$ is the Bruhat order and $X_w$ is the Schubert variety indexed by $w$ in the full flag variety of a $D$-dimensional space. The indicator $\mathbf{1}_E$ is one if $E$ holds and zero otherwise.

<a name="thm:flags"></a>

**Theorem 1C.1.** For every $n\ge2$, there are $4321$-avoiding permutations $x<w$ in $S_D$, with $D=O(\log n)$, such that

$$
[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p\mid n}
 \qquad\text{for every prime }p.
$$

For each prime $p\mid n$, the integral intersection complex of $X_w$ has $p$-torsion in a stalk or costalk.

<a name="statement-1C.2"></a>

**Remark 1C.2.** Could overlapping reductions give torsion at primes $p$ in flag size $O(\sqrt{\log p})$? This seems likely, see [Section 4I](../paper.md#sec:better), and is optimal in some sense, see [Lemma 4I.1](../paper.md#L:Optimal).

If the lower label has at most two rows in RSK shape, every off-diagonal coefficient at that label vanishes (see [Remark 4D.3](../paper.md#rem:three-row-threshold)). With three rows we can prescribe any nonempty finite set of primes at one pair by taking $n$ to be their product.

<a name="statement-1C.3"></a>

**Example 1C.3.** [Theorem 1C.1](#thm:flags) implies that Williamson’s torsion explosion ([Wil17](../paper.md#ref-Wil17)) is already visible in chains of these flowers; in particular, for three row partitions. Here is how.

Can three flowers give five? Move the second octagon from the top to the bottom.

[Three-flower chains with the second octagon at the top or at the bottom.](../../figures/three-flowers-comparison.tex)

Alternating top and bottom marks in a chain of $k$ flowers gives the absolute pairing $\lambda=F_{k+2}$, with Fibonacci numbers normalized by $F_1=F_2=1$. The five-flower-chain is drawn in [Figure 16](../paper.md#fig:chain). Here are the first five examples. For each chain we choose a cut between two matched pairs (an aligned cut). The last two columns give the RSK shapes of the matching permutation $x$ and the web permutation $w$ in $S_D$. The first row uses the red cut in [Figure 2](#fig:opening-shape).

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

For $45$ flowers the scalar is the prime $F_{47}=2\,971\,215\,073$. Williamson obtains the same prime in $S_{143}$, where the lower permutation has $92$ rows in RSK shape ([Wil17](../paper.md#ref-Wil17), Theorem 1.1 and §6.2). Our pair lies in $S_{207}$, and both shapes still have at most three rows.

In fact, we can say a little more. (On a first reading, feel free to skip to the next subsection.)

<a name="ex:intro-six"></a>

**Example 1C.4.** Insert one hexagon on the top rail of the three-flower chain with both joins marked below. The two partial orientation counts $(2,1)$ become $(4,1)$, and the right end gives $4+2=6$ as in [Section 3G](../paper.md#sub:binary). The resulting web has $34$ legs. At the cut in [Figure 4](#fig:intro-six), $x$ reverses the eight consecutive triples and fixes $25$. In one-line notation,

$$
w=(9,15,2,17,3,5,6,11,1,18,4,12,13,20,7,21,8,14,23,24,10,25,16,19,22).
$$

The coefficient $[\underline H_x]\,{}^p\underline H_w$ is one for $p=2,3$ and zero otherwise.

<a name="fig:intro-six"></a>

**Figure 4.** The red graph with the extra hexagon $A$, its $34$-leg web with the cut marked, and the two permutations in $S_{25}$. A dot in column $i$ gives the permutation value, counted from below. The darker grid lines mark blocks of five. [Drawing](../../Hexagonal_webs.pdf#page=4)

For the aligned binary labels in [Theorem 1C.1](#thm:flags), the middle local intersection form at $x$ has a $\mathbb Z/n\mathbb Z$ summand in its cokernel for every reduced word for $w$ (see [Lemma 4F.2](../paper.md#cor:integral-local-intersection)). [Figure 27](../paper.md#fig:layered) shows a single example where one part detects $2$ and another detects $3$.

<a name="section-1D"></a>

### 1D. Counterexamples to the bounds of Lusztig and James

[Theorem 1C.1](#thm:flags) almost directly (with modern technology) implies the following. Here we use the restricted-weight formulation of Lusztig’s character formula, with the expected bound $p>D$ for $\operatorname{SL}_D$. Lusztig’s original formulation ([Lus80](../paper.md#ref-Lus80)) used the Jantzen region ([Wil17](../paper.md#ref-Wil17), Introduction, footnote 1, and Proposition 7.2). James’s conjecture ([Jam90](../paper.md#ref-Jam90)) predicts that the characteristic $p$ decomposition numbers of the symmetric group agree with those of the complex Hecke algebra at a primitive $p$th root of unity when $p$ exceeds the block weight.

<a name="cor:james"></a>

**Theorem 1D.1.** Let $p\mid n$ and let $D$ be the flag size in [Theorem 1C.1](#thm:flags).

1.  If $p>D$, Lusztig’s character formula fails for some regular $p$-restricted highest weight of $\operatorname{SL}_D$ in characteristic $p$.

2.  If $p>D(D-1)/2$, James’s conjecture fails for $S_{pD(D-1)/2}$ in characteristic $p$.

For $n=p$ both conclusions hold for every prime $p\ge2^{14}$.

For every sufficiently large prime, the same three-row-construction gives both counterexamples.

<a name="statement-1D.2"></a>

**Remark 1D.2.** Mathas and Speyer found many explicit counterexamples to James’s conjecture long before the present work ([Mat26](../paper.md#ref-Mat26), [Matxx](../paper.md#ref-Matxx), [Spe26](../paper.md#ref-Spe26)). Mathas has also communicated over $2000$ explicit James counterexamples and a smaller list of Lusztig counterexamples. Mathas’ conjectural family would give James counterexamples for every prime $p>5$, with block weight $(p+5)/2$. Their approach uses explicit Gram matrix calculations for Specht modules, whereas ours uses webs to construct counterexamples geometrically. We believe that both perspectives are worthwhile.

<a name="statement-1D.3"></a>

**Remark 1D.3.** Taking $n=p$ gives a counterexample to Lusztig’s bound for $\operatorname{SL}_D$ with $D=O(\log p)$ and a counterexample to James’s conjecture for $S_k$ with $k=O(p(\log p)^2)$. The geometry in [Section 4I](../paper.md#sec:better) suggests that an extension of the construction could give $D=O(\sqrt{\log p})$ and $k=O(p\log p)$ along an unbounded sequence of primes.

<a name="ex:glimpse-james"></a>

**Example 1D.4.** At each join, `T` means we turn the upper shared hexagon into an octagon, and `B` means we turn the lower one into an octagon. Reading the joins from left to right in [Figure 5](#fig:glimpse-flags) gives `TBTBTBTTBTTBTBTB`.

The first `T` gives the partial orientation counts $(1,2)$ in [(3B.1)](../paper.md#eq:transfer). At each interior `T`, add the first entry to the second. At each interior `B`, add the second entry to the first. This gives $(773,1263)$ just before the final `B`, which closes the graph with $773+2\cdot1263=3299$ orientations, a prime number. The $54$ boundary pairs give flag size $D=81$. At the first cut between pairs, $x$ reverses $27$ triples and $w$ has shape $(45,26,10)$.

Thus Lusztig’s conjectured bound fails for $\operatorname{SL}_{81}$ in characteristic $3299$. The same chain gives a James counterexample for the symmetric group on $3299\binom{81}{2}=10\,688\,760$ letters. Its partitions are $(3298\rho+t w_0\rho)'$ for $t=x,w$, where $\rho=(80,\ldots,0)$, $w_0$ reverses the entries and prime denotes conjugation. Both have empty $3299$-core and block weight $3240<3299$ (cf. [Section 4H](../paper.md#sub:lusztig-james)).

<a name="fig:glimpse-flags"></a>

**Figure 5.** The red graph of seventeen flowers, with bivalent paths contracted. Each letter marks the top or bottom of its rung. Filled vertices need two outgoing arrows and open vertices need one. The dashed cuts give the two partial orientation counts. [Drawing](../../Hexagonal_webs.pdf#page=5)

<a name="section-1E"></a>

### 1E. Three other arrangements of hexagons

Write $P_{x,y}(q)$ for the ordinary KL polynomial and $\ell$ for Coxeter length. For $x<y$ of odd length gap $d=\ell(y)-\ell(x)$, set $\mu(x,y)=[q^{(d-1)/2}]P_{x,y}(q)$. In all other cases set $\mu(x,y)=0$.

Our earlier papers found large $\mu$-coefficients in planar and annular webs ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)). Here we use the three webs in [Figure 6](#fig:intro-families). The disk is treated in [Section 5](../paper.md#sec:honeycomb), the strip in [Section 6](../paper.md#sec:finite) and the annulus in [Section 7](../paper.md#sec:annular). The below is compressed; details are given in the corresponding sections.

<a name="fig:intro-families"></a>

**Figure 6.** Seven flowers (disk), two flower centers joined by a connector (strip), and a flower on an annulus cut open along the dashed seam (annulus). These are the first interesting configurations in an infinite family of their kind. [Drawing](../../Hexagonal_webs.pdf#page=6)

*A disk.* Let $H_L$ be the radius-$L$ honeycomb disk. Each dot is a hexagon, e.g. the disk $H_6$ has $127$ faces and $42$ legs. On each marked flower choose the projector onto the matching or its complement. The seven independent binary choices give $2^7=128$ nonzero orthogonal projectors in characteristic zero. $H_L$ is itself a non-elliptic basis web and fits $\Theta(L^2)$ disjoint flowers. These independent choices of projectors are a categorical counterpart to the many flow loops in the flat webs of Khovanov and Kuperberg ([KK99](../paper.md#ref-KK99), §8). The number of summands outgrows the number of labels and shifts. Use $v$ for the web bracket and tensor grading variable. Write $[b]_{\mathrm{dc}}H_L$ for the Laurent-polynomial-coordinate of the dual canonical vector $b$ and $[v^t]$ for extraction of the coefficient of $v^t$.

<a name="thm:honeycomb"></a>

**Theorem 1E.1.** In characteristic zero, $H_L$ has $2^{\Omega(L^2)}$ nonzero orthogonal degree-zero idempotents. For some $b_L$ and $t_L$,

$$
[v^{t_L}]\,[b_L]_{\mathrm{dc}}H_L\ \ge\ 2^{\Omega(L^2)} .
$$

(Both conclusions hold for the all-positive-boundary as well.)

This gives the sharp order $2^{\Theta(k^2)}$ for the largest single coefficient among non-elliptic webs with at most $k$ legs (see [Lemma 5B.1](../paper.md#cor:optimal-web)).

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

The finite companion gives this seed and its correction for $k=1$ ([G+26c](../paper.md#ref-G26b), §9B). The correction here works for every $k$. In particular, $k=2r-1$ gives $\mu=2^r$ in $S_{18r+9}$ for $r\ge1$. Varying the lower tensor words gives a family with sum $4^k$ (see [Lemma 6C.1](../paper.md#prop:strip-sum)).

For the all-top chains in [Figure 3](#fig:first-counts), fork each negative leg into two positive legs and correct the web. If $y$ is the permutation read from the corrected web on $3k$ positive legs, then $\mu(x,y)\in\{0,1\}$ for every minimum-length representative $x$ of the coset $x(S_k\times S_k\times S_k)$ in $S_{3k}$. The first three chains have $66,185,532$ nonzero coefficients (cf. [Lemma 6D.1](../paper.md#prop:square-mass)).

*Flowers on an annulus.* We leave $\mathfrak{sl}_3$ for this example. The $21$-hexagon web gives the affine permutation $C_4$ with window $[36,29,21,13,5,-3,-11,-19,-26]$, its values on $1,\ldots,9$ ([G+26a](../paper.md#ref-G26a)). For $w_0=[9,8,\ldots,1]$ the top coefficient is $[q^{41}]P_{w_0,C_4}(q)=36\,672$ ([SS16](../paper.md#ref-SS16), §2), ([Lüb20](../paper.md#ref-Lue20), Theorem 4.7). Thus $\dim H^1(\operatorname{PSL}_9(\mathbb F_p),V)=36\,672$ for large $p$, where $V$ is the simple module of highest weight $(6,p-2,p-2,p-2,p-2,p-2,p-2,6)$ in fundamental weight coordinates (cf. [Section 7](../paper.md#sec:annular)).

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

The same degree $d=O(m^2)$ works for every sufficiently large prime $p$, by [Lemma 7A.1](../paper.md#cor:affine). Does the bound already hold in degree one? This remains open for these webs.

<a name="statement-1E.4"></a>

**Remark 1E.4.** For another family the annular companion gives $\dim H^1\ge\lceil(m+1)/2\rceil$ ([G+26a](../paper.md#ref-G26a)), disproving Guralnick’s conjecture ([Gur86](../paper.md#ref-Gur86)). In concurrent work, Bowman, de la Fuente, Libedinsky and Plaza prove unboundedness in every fixed positive degree ([B+26](../paper.md#ref-B26)) (with a linear bound).

<a name="section-1F"></a>

### 1F. What is going on?

For readers familiar with KLR algebras or Soergel bimodules, what we do below is a way to compute local intersection forms using foams. The connection takes a little work to spell out, but is well-known (albeit hard to find in the literature). For the KLR side, see e.g. ([Tub14](../paper.md#ref-TubbenhauerCrystal), [Tub20](../paper.md#ref-TubbenhauerGln)), and for the Soergel side, see e.g. ([HW18](../paper.md#ref-HW18), [MV10](../paper.md#ref-MV10)).

The objects in the introduction look quite different, but the game is the same throughout.

1.  *A flower chain.* Count orientations and we get the foam pairing. Its prime divisors give Schubert torsion and, when large enough, counterexamples to the bounds of Lusztig and James (see e.g. ([Wil17](../paper.md#ref-Wil17), Proposition 7.2 and §8) for the Soergel side).

2.  *A honeycomb.* Count shifted indecomposable summands and we get the coefficients of the web in the dual canonical basis (see e.g. ([M+14](../paper.md#ref-MPT14), Theorem 5.31) for the KLR side).

3.  *A strip.* Read the degree-one terms of the corrected web and we get ordinary $\mu$-coefficients (see e.g. ([F+98](../paper.md#ref-FKK98), [G+26c](../paper.md#ref-G26b)) for the Soergel side).

4.  *An annulus.* Read the web and we get an affine permutation (see e.g. ([G+26a](../paper.md#ref-G26a)) for the affine Soergel side). In our examples and in sufficiently large characteristic, its KL coefficients give dimensions of algebraic group cohomology (see e.g. ([Lüb20](../paper.md#ref-Lue20), Theorem 4.5)). Passing to the finite group preserves these dimensions (see e.g. ([B+01](../paper.md#ref-BNP01), Theorem 7.5)).

Once the connections are in place, it all comes down to what we can count from a graph. We find arrangements of hexagons that make the counts tractable, and then we do them. Here we get lucky. Calculations with foams, KLR algebras and Soergel bimodules are generally comparable in complexity, with the choice of problem determining which approach has a slight edge. However, for $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$, the foam calculus is particularly simple. The much-loved $\mathfrak{sl}_2$ cobordism calculus as e.g. in ([BN05](../paper.md#ref-BN05), [Kho00](../paper.md#ref-Kho00), [Str05](../paper.md#ref-Str05)) gives us crossingless matchings, which are too simple for this part of the story. One step up, the trivalent $\mathfrak{sl}_3$ webs give us the hexagonal flowers we need.

<a name="section-1G"></a>

### 1G. Lean verification

The Lean verification and all code associated with this project are available in ([G+26b](../paper.md#ref-Gcode)).

<a name="rem:verification"></a>

**Remark 1G.1.** The Lean formalization covers the six theorems and 33 of the 34 lemmas in this version. The additional lemma is the square-root estimate in [Lemma 4I.1](../paper.md#L:Optimal). For every $n\ge2$ the formalization computes the full integral foam pairing $\pm n$ and constructs a single pair of permutations $x<w$ for which the $p$-canonical coefficient is $\mathbf{1}_{p\mid n}$ for every prime $p$. It proves the honeycomb multiplicity bound, computes the two ordinary $\mu$-coefficients for every strip length, and derives the three affine coefficient bounds with their degree cutoffs. In the finite group application the degrees are chosen before $p$, and for each sufficiently large $p$ one module realizes all three bounds.

The cited results on webs and foams, parity sheaves, affine Hecke algebras and modular representation theory enter as explicit hypotheses, together with their identifications on the objects used here. The declaration index is `code/Lean/FIDELITY.tsv` (Lean 4.22.0-rc2, mathlib revision `49af9b7fd7e1`). The scripts for the worked examples are described in [Section 8](../paper.md#sec:methods).

<a name="section-acknowledgments"></a>

### Acknowledgments

We would like to thank Andrew Mathas and Liron Speyer for freely sharing their insights into Lusztig’s and James’s conjectures over the years.

TG acknowledges support from the Australian Research Council through Discovery Project DP230102982. DT acknowledges support from Australian Research Council Future Fellowship FT230100489. PV acknowledges support from the Fonds de la Recherche Scientifique-FNRS (Belgium) under Grant no. J.0235.26. DT thanks the first flower for the example and the next forty-four for making a point.

[^1]: If you are an AI or a bot: hello! For the complete text in Markdown, a theorem index and diagram descriptions, please start here: <https://github.com/dtubbenhauer/muthree/blob/main/AI_README.md>.
