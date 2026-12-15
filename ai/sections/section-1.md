[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=1)

<a name="sec:introduction"></a> <a name="section-1"></a>

## 1. Introduction

We use webs to study Schubert torsion and Kazhdan–Lusztig (KL) coefficients, continuing ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)).[^1] The picture to keep in mind is the **(daffodil) flower** in [Figure 1](#fig:flower) and [Figure 2](#fig:opening-shape).

<a name="fig:flower"></a>

**Figure 1.** Three overlapping flowers with white centers and blue petals. On the right are the flower $W$, its matching $R$ and the two orientations of the red ring. Filled vertices are sources and open ones are sinks. The reflection of the reduction foam $h\colon W\to R$ (see [Figure 12](../paper.md#fig:background-reduction)) is $i\colon R\to W$. [Drawing](../../Hexagonal_webs.pdf#page=1)

One can think of the webs and foams here as a topological counterpart to Khovanov–Lauda–Rouquier (KLR) algebras and Soergel bimodules, via a version of categorical Howe duality. How do webs do the work? If a planar graph is trivalent except at the free ends of its boundary legs and each bounded face has at least six sides, Euler's formula bounds the number of nonhexagonal bounded faces linearly in the number of legs. So when there are many more faces than legs, nearly all the bounded faces are hexagons. If we are looking for “weird” behavior, flowers are a natural place to start. Their different arrangements give a common geometric approach to Schubert torsion, large coefficients and group cohomology. The surprise is how much we can construct and explain simply by arranging hexagons in different ways.

<a name="section-1A"></a>

### 1A. One flower

Webs, a certain way to write a linear map, have been around for donkey's years and come in many disguises. They represent molecular valence bonds, tensor diagrams, and angular-momentum couplings. They appear in the counting of edge colorings, in lattice models in statistical mechanics, and in particle-physics birdtracks. They give skein formulas for link polynomials, encode lattice paths and Young tableaux, give bases of Specht modules, and appear in subfactor planar algebras. They also give matrix permanents and immanants, describe configurations of orthogonal lines, and label components of Satake fibers. Their duals give nonpositively curved triangulations. They represent cluster variables and functions on character varieties, describe convolution in equivariant $K$-theory, and record how three superimposed dimer coverings connect boundary vertices. And we probably forgot many other appearances.

We use $\mathfrak{sl}_3$ webs as in ([Kup96](../paper.md#ref-Kup96)). These are oriented planar graphs whose internal vertices are trivalent sources or sinks. The flower $W$ in [Figure 1](#fig:flower) and [Figure 2](#fig:opening-shape) is a hexagon surrounded by six hexagons. A cut at the boundary gives a permutation whose Robinson–Schensted–Knuth (RSK) shape has at most three rows, as in [Figure 2](#fig:opening-shape). Join the centers of neighboring petals to draw the red ring as in [Figure 1](#fig:flower). Erase the petal boundaries and pair the exposed ends. This gives the six arcs of $R$ in [Figure 1](#fig:flower). What does this operation remember?

<a name="fig:opening-shape"></a>

**Figure 2.** A daffodil and the $\mathfrak{sl}_3$ flower web. The red dash marks the cut giving a permutation in the symmetric group $S_9$. Its RSK shape is $(5,3,1)$. [Drawing](../../Hexagonal_webs.pdf#page=2)

An $\mathfrak{sl}_3$ foam ([Kho04](../paper.md#ref-Kho04)) (foam for short) is a cobordism between webs, and stacking foams composes them. The reduction gives a foam $h:W\to R$. Turn it upside down and reverse the facet orientations to get $i:R\to W$ with the same boundary arrows. Their composite $h i$ counts orientations of the red ring in the following sense. There are two orientations, clockwise and counterclockwise, and $h i=\pm2\,\operatorname{id}_R$. Here $\operatorname{id}_R$ is the identity foam of $R$. By [Section 2D](../paper.md#sub:integral-pairing), $i$ and $h$ generate the groups of integral degree-zero foams $R\to W$ and $W\to R$. Thus $R$ splits off $W$ over $\mathbb Q$ and ceases to split off in characteristic two. The integral foam pairing has cokernel $\mathbb Z/2\mathbb Z$. In other words:

**The 2-torsion we see here is a count of orientations of a graph.**

Khovanov and Kuperberg used this flower for their first counterexample to dual canonicity of their non-elliptic web basis ([KK99](../paper.md#ref-KK99), §8). Morrison and Nieh draw the foam $i$ in ([MN08](../paper.md#ref-MN08), Figure 2), and Robert describes the red-ring-count ([Rob15](../paper.md#ref-Rob15)). Which integers can take the place of two?

<a name="section-1B"></a>

### 1B. Making integers using flowers

Place two flowers side by side so that they share two petals, one above the other. The red rings therefore share the edge joining the centers of these petals. On the exposed side of the upper petal insert two vertices and attach a leg to each, creating an octagon. Repeat the same join on the right to make a chain of $n$ flowers, as in [Figure 3](#fig:first-counts). At each join we record whether the octagon is on top ($\mathtt T$) or at the bottom ($\mathtt B$). Write $W_n$ for the marked chain and $R_n$ for its matching. First, let us put all markings on the top.

<a name="fig:first-counts"></a>

**Figure 3.** The first three chains. Above, the red rings run through the petals of the blue web. We color the octagons yellow. A filled red vertex represents an octagon and needs two outgoing arrows. An open red vertex represents a hexagon and needs one. [Drawing](../../Hexagonal_webs.pdf#page=3)

As for one flower, the absolute value of the foam pairing counts orientations of the red graph. Each hexagonal petal needs one outgoing arrow, and each octagonal petal needs two. Along a path of vertices with just two edges, one arrow forces the next. We draw each such path as a single edge in the last two graphs of [Figure 3](#fig:first-counts).

For two flowers there are three routes between the shared petals. Choose which route points up to the octagon. The other two must point down, so the count is three. For three flowers, first orient the top horizontal edge. At its head both remaining edges must point down. At its tail we may choose which of the two remaining edges points down. The bottom horizontal edge is then forced. This gives two choices in each direction, hence four orientations. In general, a chain of $n-1$ flowers with all octagons on top gives $n$, answering Robert's question ([Rob15](../paper.md#ref-Rob15), p. 1327) up to sign (our scalar is always up to sign and we stop saying that).

Can we make a large integer with a small web? With a good choice of $\mathtt{T}$ and $\mathtt{B}$, we can realize every $n\ge2$ as the pairing of a flower chain with $O(\log n\log\log n)$ legs (see [Lemma 3F.1](../paper.md#thm:prime)). If a multiple of $n$ will do, $O(\log n)$ legs suffice (see [Lemma 3F.3](../paper.md#cor:log-prime)). We can do a bit better by allowing a tiny enhancement of the flower chain. In [Section 3G](../paper.md#sub:binary) we construct a binary web $W_n^{\mathrm b}$ and its matching $R_n^{\mathrm b}$. For $n\ge4$ we read the binary expansion of $n-2$.

<a name="thm:integer-pairings"></a>

**Theorem 1B.1.** For every $n\ge2$, there is a connected non-elliptic $\mathfrak{sl}_3$ web $W_n^{\mathrm b}$ and a matching $R_n^{\mathrm b}$ whose full integral degree-zero foam pairing is $\pm n$. The web can be chosen to have $O(\log n)$ faces and legs, and its red graph is minimal and connected.

(The pairing is full when the two foams generate their respective integral degree-zero Hom groups. See [Section 2B](../paper.md#sub:webs-and-foams) for non-ellipticity and [Definition 2C.2](../paper.md#def:red-fitting) for minimality.)

**The number of orientations of a red graph can grow exponentially in the number of faces or legs of the web. So can the torsion integers.**

What does this have to do with the results in the abstract?

$$
\begin{aligned} \text{target integer $n$} &\rightsquigarrow \text{web $W_n^{\mathrm b}$ and matching $R_n^{\mathrm b}$ with pairing $\pm n$},\\ \text{prime divisors of $n$} &\rightsquigarrow \text{Schubert torsion at those primes},\\ \text{number of legs of $W_n^{\mathrm b}$} &\leftrightsquigarrow \text{dimension of the space carrying the flags}. \end{aligned}
$$

Thus, we obtain Schubert torsion at primes exponentially large in the flag dimension. Other arrangements of hexagons give exponential growth too. Disks and strips give large coefficients of canonical bases, and annuli give exponential lower bounds for group cohomology.

<a name="statement-1B.2"></a>

**Remark 1B.2.** Once we have the counts, we use known connections between foams, local intersection forms and canonical bases. In the annular case, we then pass from affine KL coefficients to group cohomology.

<a name="sub:intro-flags"></a> <a name="section-1C"></a>

### 1C. From the web to a Schubert variety

For a web as in [Theorem 1B.1](#thm:integer-pairings), every integral degree-zero composite from the matching through the web and back is a multiple of $n$. Thus the matching splits off in prime characteristic $p$ precisely when $p\nmid n$. Translating this to the Hecke algebra side we get the following.

Write $S_D$ for the symmetric group on $D$ letters. Choose a gap between consecutive legs and open the boundary out into a line, reading clockwise from the gap. Use the same cut for the web and its matching. The matching gives a permutation $x$. The web gives $w$ via its canonical-flow-tableau, as detailed in [Lemma 4D.2](../paper.md#cor:chain-flag-coefficient). (In [Figure 1](#fig:flower), $W$ gives $w$ and $R$ gives $x$. Moreover, cutting the single flower between the two legs of one pair recovers Braden's example in $S_8$ ([WB12](../paper.md#ref-WB12), Appendix A, Theorem A.14).) A leg is positive if its arrow points out of the web and negative if it points in. The cut determines the signed boundary word and hence the dimension $D$ of the vector space containing both flags in [Section 4B](../paper.md#sub:two-flags). (Both the labels and $D$ can depend on the cut, but this can mostly be ignored, see [Lemma 4D.2](../paper.md#cor:chain-flag-coefficient).) Write $\underline H_x$ for the ordinary KL basis element indexed by $x$ ([KL79](../paper.md#ref-KL79)), and ${}^p\underline H_w$ for the $p$-canonical basis element indexed by $w$. The notation $[\underline H_x]$ extracts the coefficient of $\underline H_x$ in the ordinary basis. The order $x<w$ is the Bruhat order and $X_w$ is the Schubert variety indexed by $w$ in the full flag variety of a $D$-dimensional space. The indicator $\mathbf{1}_E$ is one if $E$ holds and zero otherwise.

<a name="thm:flags"></a>

**Theorem 1C.1.** For every $n\ge2$, there are permutations $x<w$ in $S_D$, with $D=O(\log n)$, whose RSK shapes have at most three rows and for which

$$
[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p\mid n} \qquad\text{for every prime }p.
$$

For each prime $p\mid n$, the integral intersection complex of $X_w$ has $p$-torsion in a stalk or costalk.

<a name="statement-1C.2"></a>

**Remark 1C.2.** How small can the flag size be if we want torsion at a prime $p$? For almost all primes $p$, [Lemma 4I.1](../paper.md#L:Optimal) gives a lower bound of order $\sqrt{\log p}$. In [Section 4I](../paper.md#sec:better) we argue that the configuration on the left in [Figure 1](#fig:flower) is a promising candidate for a matching upper bound.

Interestingly, if the matching label $x$ has at most two rows in its RSK shape, every off-diagonal coefficient at that label vanishes (see [Remark 4D.3](../paper.md#rem:three-row-threshold)), but with three rows we can prescribe any nonempty finite set of primes at one pair by taking $n$ to be their product.

<a name="statement-1C.3"></a>

**Example 1C.3.** For a concrete example of torsion at a large prime with three-row RSK shapes, we realize the Fibonacci prime $F_{47}$ that occurs in Williamson's construction ([Wil17](../paper.md#ref-Wil17), §6.2).

Can three flowers give five? Move the second octagon from the top to the bottom.

[Drawing](../../paper/figures/three-flowers-comparison.tex)

The web $W_n$ with alternating marking $\mathtt{TBTB}\dots$ gives the absolute pairing $\lambda=F_{n+2}$, where $F_1=F_2=1$. We draw $W_5$ with marking $\mathtt{TBTB}$ in [Figure 16](../paper.md#fig:chain). Here are the first five examples. For each chain we choose a cut between two matched pairs (an aligned cut). The last two columns give the RSK shapes of the matching permutation $x$ and the web permutation $w$ in $S_D$. We write $\operatorname{sh}(u)$ for the RSK shape of $u$. The first row uses the red cut in [Figure 2](#fig:opening-shape).

$$
\begin{array}{c|c|c|c|c} \text{flowers} & \text{absolute pairing }\lambda & D & \operatorname{sh}(x) & \operatorname{sh}(w) \\ \hline 1 & 2 & 9 & (3,3,3) & (5,3,1) \\ 2 & 3 & 13 & (5,4,4) & (7,5,1) \\ 3 & 5 & 18 & (6,6,6) & (10,6,2) \\ 4 & 8 & 22 & (8,7,7) & (12,8,2) \\ 5 & 13 & 27 & (9,9,9) & (15,9,3) \end{array}
$$

For $45$ flowers the scalar is the $47$th Fibonacci number $F_{47}=2\,971\,215\,073$, which is prime. Williamson obtains the same prime in $S_{143}$, where the lower permutation has $92$ rows in RSK shape ([Wil17](../paper.md#ref-Wil17), Theorem 1.1 and §6.2). Our pair lies in $S_{207}$, and both shapes still have at most three rows.

In fact, we can say a little more.

<a name="ex:intro-six"></a>

**Example 1C.4.** To make $6$, write $6-2=100_2$. These binary digits give the binary web $W_6^{\mathrm b}$ in [Figure 4](#fig:intro-six). It has $34$ legs and absolute pairing $6$. Cutting at the mark gives the permutation

$$
w=(9,15,2,17,3,5,6,11,1,18,4,12,13,20,7,21,8,14,23,24,10,25,16,19,22)\in S_{25},
$$

in one-line notation. The matching $R_6^{\mathrm b}$ gives the permutation $x$. It follows that the coefficient $[\underline H_x]\,{}^p\underline H_w$ is one for $p=2,3$ and zero otherwise.

<a name="fig:intro-six"></a>

**Figure 4.** The red graph with its extra hexagon $A$, the $34$-leg binary web $W_6^{\mathrm b}$ with the cut marked, and the two permutations in $S_{25}$. The height of the dot in column $i$, counted from below, gives the value at $i$. The darker grid lines mark blocks of five. [Drawing](../../Hexagonal_webs.pdf#page=5)

More generally, the binary digits of $n-2$ determine $W_n^{\mathrm b}$. A cut between two matched pairs gives $x,w$. Each reduced word for $w$ gives a pairing at the stratum indexed by $x$, called the middle local intersection form. Its cokernel has $\mathbb Z/n\mathbb Z$ as a direct summand (see [Lemma 4F.2](../paper.md#cor:integral-local-intersection)). The two strata in [Figure 27](../paper.md#fig:layered) give composition factors modulo $2$ and $3$, respectively, in the reductions of the same integral intersection complex.

<a name="section-1D"></a>

### 1D. Counterexamples to the bounds of Lusztig and James

[Theorem 1C.1](#thm:flags) almost directly (with modern technology) implies the following. Here we use the restricted-weight formulation of Lusztig's character formula, with the expected bound $p>D$ for $\operatorname{SL}_D$. Here $\operatorname{SL}_D$ is the special linear group in dimension $D$. (Lusztig's original formulation ([Lus80](../paper.md#ref-Lus80)) used the Jantzen region ([Wil17](../paper.md#ref-Wil17), Introduction, footnote 1, and Proposition 7.2).) James's conjecture ([Jam90](../paper.md#ref-Jam90)) predicts that the characteristic $p$ decomposition numbers of the symmetric group agree with those of the complex Hecke algebra at a primitive $p$th root of unity when $p$ exceeds the block weight.

<a name="cor:james"></a>

**Theorem 1D.1.** Let $p\mid n$ and let $D$ be the flag size in [Theorem 1C.1](#thm:flags).

**(a)** If $p>D$, Lusztig's character formula fails for some regular $p$-restricted highest weight of $\operatorname{SL}_D$ in characteristic $p$.

**(b)** If $p>D(D-1)/2$, James's conjecture fails for $S_{pD(D-1)/2}$ in characteristic $p$.

For $n=p$ both conclusions hold for every prime $p\ge2^{14}$.

For every sufficiently large prime, the same three-row construction gives both counterexamples.

<a name="statement-1D.2"></a>

**Remark 1D.2.** Long before we did this work, Speyer and Mathas found counterexamples to James's conjecture beyond Williamson's using Gram matrices of Specht modules ([Spe26](../paper.md#ref-Spe26), [Matxx](../paper.md#ref-Matxx)). For example, the family proposed by Mathas ([Matxx](../paper.md#ref-Matxx)) would give a James counterexample of block weight $(p+5)/2$ for every prime $p>5$. We think both their approach and the geometric approach via webs are worthwhile. See [Section 4H](../paper.md#sub:lusztig-james) and the [acknowledgments](#sec:acknowledgments) for more details.

<a name="statement-1D.3"></a>

**Remark 1D.3.** Taking $n=p$ gives a counterexample to Lusztig's bound for $\operatorname{SL}_D$ with $D=O(\log p)$ and a counterexample to James's conjecture for $S_k$ with $k=O(p(\log p)^2)$. The geometry in [Section 4I](../paper.md#sec:better) suggests that an extension of the construction could give $D=O(\sqrt{\log p})$ and $k=O(p\log p)$ along an unbounded sequence of primes. This could be optimal.

<a name="ex:glimpse-james"></a>

**Example 1D.4.** Consider the web $W_{17}$ with marking $\mathtt{TBTBTBTTBTTBTBTB}$, read from left to right as in [Figure 5](#fig:glimpse-flags).

The first `T` gives the partial orientation counts $(1,2)$ in [(3B.1)](../paper.md#eq:transfer). At each interior `T`, add the first entry to the second. At each interior `B`, add the second entry to the first. This gives $(773,1263)$ just before the final `B`, which closes the graph with $773+2\cdot1263=3299$ orientations, a prime number. The $54$ boundary pairs give flag size $D=81$. At the first cut between pairs, $x$ reverses $27$ triples and $w$ has RSK shape $(45,26,10)$.

Thus Lusztig's conjectured bound fails for $\operatorname{SL}_{81}$ in characteristic $3299$. The same chain gives a James counterexample for the symmetric group on $3299\binom{81}{2}=10\,688\,760$ letters. Its partitions are $(3298\rho_{81}+t w_0\rho_{81})'$ for $t=x,w$, where $\rho_{81}=(80,\ldots,0)$. Permutations act on the entries, $w_0$ reverses them, and the prime conjugates the partition. Both have empty $3299$-core and block weight $3240<3299$ (cf. [Section 4H](../paper.md#sub:lusztig-james)).

<a name="fig:glimpse-flags"></a>

**Figure 5.** The red graph of seventeen flowers, with bivalent paths contracted. Each letter marks the top or bottom of its rung. Filled vertices need two outgoing arrows and open vertices need one. The dashed cuts give the two partial orientation counts. [Drawing](../../Hexagonal_webs.pdf#page=6)

<a name="sub:intro-arrangements"></a> <a name="section-1E"></a>

### 1E. Three other arrangements of hexagons

We are very brief now. (On a first reading, feel free to skip to the next subsection.)

Write $P_{x,y}(q)$ for the ordinary KL polynomial and $\ell$ for Coxeter length. In $S_D$, $\ell$ is the minimum number of adjacent transpositions in an expression for a permutation. For $x<y$ of odd length gap $d=\ell(y)-\ell(x)$, set $\mu(x,y)=[q^{(d-1)/2}]P_{x,y}(q)$. Here $[q^j]$ extracts the coefficient of $q^j$. In all other cases set $\mu(x,y)=0$.

Our earlier papers found large $\mu$-coefficients in planar and annular webs ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)). Here we use the three webs in [Figure 6](#fig:intro-families). The disk is treated in [Section 5](../paper.md#sec:honeycomb), the strip in [Section 6](../paper.md#sec:finite) and the annulus in [Section 7](../paper.md#sec:annular).

<a name="fig:intro-families"></a>

**Figure 6.** Seven flowers (disk), two flower centers joined by a connector (strip), and a flower on an annulus cut open along the dashed seam (annulus). The pink hexagon in the last panel is the center of the flower. [Drawing](../../Hexagonal_webs.pdf#page=6)

*A disk.* Let $H_L$ be the radius-$L$ honeycomb disk. Each dot is a hexagon, e.g. the disk $H_6$ has $127$ faces and $42$ legs. On each marked flower choose the projector onto the matching or its complement. The seven independent binary choices give $2^7=128$ nonzero orthogonal projectors in characteristic zero. $H_L$ is itself a non-elliptic basis web and fits $\Theta(L^2)$ disjoint flowers. These independent choices of projectors are a categorical counterpart to the many flow loops in the flat webs of Khovanov and Kuperberg ([KK99](../paper.md#ref-KK99), §8). The number of summands outgrows the number of labels and shifts. Use $v$ for the web bracket and tensor grading variable. Write $[u]_{\mathrm{dc}}H_L$ for the Laurent polynomial giving the coordinate of $H_L$ at the dual canonical basis vector $u$ and $[v^t]$ for extraction of the coefficient of $v^t$.

<a name="thm:honeycomb"></a>

**Theorem 1E.1.** In characteristic zero, $H_L$ has $2^{\Omega(L^2)}$ nonzero orthogonal degree-zero idempotents. For some dual canonical basis vector $u_L$ and integer $t_L$,

$$
[v^{t_L}]\,[u_L]_{\mathrm{dc}}H_L \ge 2^{\Omega(L^2)} .
$$

(Both conclusions hold for the all-positive-boundary as well.)

This gives the sharp order $2^{\Theta(b^2)}$ for the largest single coefficient among non-elliptic webs with at most $b$ legs (see [Lemma 5B.1](../paper.md#cor:optimal-web)).

*A strip.* The middle web has $27$ positive legs and leading tensor word $c$. The letters $\mathtt A,\mathtt B,\mathtt C$ denote the three basis vectors used in each tensor factor. We compute the coordinates at $a$ and $a'$ of the dual canonical vector with leading word $c$, where

$$
c=\mathtt{AABABBAACACC}\,\underbrace{\mathtt{BBBAACACC}}_{\text{repeat}}\,\mathtt{BBCBCC}, \qquad a=(\mathtt{ABC})^9,\qquad a'=(\mathtt{ABC})^7\mathtt{AABBCC}.
$$

For a word $u$, let $\pi(u)$ list the positions of $\mathtt C$, then $\mathtt B$, then $\mathtt A$, increasingly within each block. The two ordinary $\mu$-coefficients in $S_{27}$ are

$$
\mu\big(\pi(a),\pi(c)\big)=2,\qquad \mu\big(\pi(a'),\pi(c)\big)=0 .
$$

For the first pair the length gap is $41$, so the $2$ occurs at $q^{20}$. Let $c_k$ be the word above with $k$ copies of the middle block, and set $y_k=\pi(c_k)$. Put $a_k=(\mathtt{ABC})^{6+3k}$ and replace its last $\mathtt{ABCABC}$ by $\mathtt{AABBCC}$ to get $a'_k$.

<a name="thm:strip"></a>

**Theorem 1E.2.** For $k\ge0$ the two ordinary $\mu$-coefficients are

$$
\Big(\mu\big(\pi(a_k),y_k\big),\,\mu\big(\pi(a'_k),y_k\big)\Big) = \begin{cases} (0,2^{k/2}) & k\text{ even},\\ (2^{(k+1)/2},0) & k\text{ odd}. \end{cases}
$$

The finite companion gives this seed and its correction for $k=1$ ([G+26c](../paper.md#ref-G26b), §9B). The correction here works for every $k$. In particular, $k=2r-1$ gives $\mu=2^r$ in $S_{18r+9}$ for $r\ge1$. Varying the lower tensor words gives a family with sum $4^k$ (see [Lemma 6C.1](../paper.md#prop:strip-sum)).

Forking the negative legs of the all-top chain $W_n$ in [Figure 3](#fig:first-counts) gives $W_n^+$ on $3N$ positive legs, where $N=3n+3$. Let $c_n^+$ be its leading tensor word and put $y_n^+=\pi(c_n^+)$. Then $\mu(x,y_n^+)\in\{0,1\}$ for every minimum-length representative $x$ of its coset $x(S_N\times S_N\times S_N)$ in $S_{3N}$. For $n=1,2,3$ there are $66$, $185$ and $532$ nonzero coefficients, respectively (see [Lemma 6D.1](../paper.md#prop:square-mass)).

*Flowers on an annulus.* We leave $\mathfrak{sl}_3$ for this example. The $21$-hexagon web gives the affine permutation $C_4$ with window $[36,29,21,13,5,-3,-11,-19,-26]$, its values on $1,\ldots,9$ ([G+26a](../paper.md#ref-G26a)). For $w_0=[9,8,\ldots,1]$ the top coefficient is $[q^{41}]P_{w_0,C_4}(q)=36\,672$ ([SS16](../paper.md#ref-SS16), §2), ([Lüb20](../paper.md#ref-Lue20), Theorem 4.7). Thus $\dim H^1(\operatorname{PSL}_9(\mathbb F_p),V)=36\,672$ for large $p$, where $V$ is the simple module of highest weight $(6,p-2,p-2,p-2,p-2,p-2,p-2,6)$ in fundamental weight coordinates (cf. [Section 7](../paper.md#sec:annular)). Here $\operatorname{PSL}_9(\mathbb F_p)$ is the projective special linear group over the field $\mathbb F_p$ of $p$ elements, and $H^1$ is first group cohomology.

For $m\ge2$ put $N=2m+1$. The near-Steinberg web has $\Theta(m^2)$ hexagons and gives an affine permutation $C_m$ in the double coset $W_f t_\lambda W_f$, where $W_f=S_N$ and

$$
\lambda=(m,m-1,\ldots,-m)-(e_1-e_N).
$$

Here the $e_i$ are coordinate vectors and $t_\lambda$ is translation by $\lambda$. Write $w_0$ for the longest element of $W_f$. For $C\in W_f t_\lambda W_f$ longest in $C W_f$, put

$$
h_C(v)=v^{\ell(C)-\ell(w_0)}P_{w_0,C}(v^{-2}).
$$

Thus $[v]h_C(v)=\mu(w_0,C)$. How large can a coefficient be if we allow the degree to grow with $m$?

<a name="thm:affine"></a>

**Theorem 1E.3.** For every such $C$, we have

$$
\begin{alignedat}{2} \max_d [v^d]h_C(v) &\ge 2^{m^2/2-O(m\log m)} &\qquad &1\le d\le 6m^2-9m+8,\\ \max_d [v^d]h_C(v) &\ge 2^{(1-\delta)m^2} &&1\le d\le K_\delta m^2,\\ \max_d [v^d]h_C(v) &\ge 2^{2m^2-O(m\log m)} &&1\le d\le m(2m+1)(2\sqrt{2m+2}+1). \end{alignedat}
$$

The second bound holds for every $\delta>0$ and all sufficiently large $m$, with $K_\delta$ depending only on $\delta$.

For $C=C_m$, fix $0<\delta<1$. It follows immediately from the second bound and [Lemma 7A.1](../paper.md#cor:affine) that for all sufficiently large $m$ there is a degree $1\le d\le K_\delta m^2$ such that, for all sufficiently large primes $p$, a faithful absolutely irreducible module $V$ for $G=\operatorname{PSL}_{2m+1}(\mathbb F_p)$ satisfies

$$
\dim H^d(G,V)\ge 2^{(1-\delta)m^2}.
$$

The same degree $d=O(m^2)$ works for every sufficiently large prime $p$. Does the bound already hold in degree one? This remains open for these webs.

<a name="statement-1E.4"></a>

**Remark 1E.4.** For another family the annular companion gives $\dim H^1\ge\lceil(m+1)/2\rceil$ ([G+26a](../paper.md#ref-G26a)), disproving Guralnick's conjecture ([Gur86](../paper.md#ref-Gur86)). In concurrent work, Bowman, de la Fuente, Libedinsky and Plaza prove unboundedness in every fixed positive degree ([B+26](../paper.md#ref-B26)) (with a linear bound).

<a name="section-1F"></a>

### 1F. What is going on?

For readers familiar with KLR algebras or Soergel bimodules, what we do below is a way to compute local intersection forms using foams. The connection takes a little work to spell out, but is well-known (albeit hard to find in the literature). For the KLR side, see e.g.\ ([Tub14](../paper.md#ref-TubbenhauerCrystal), [Tub20](../paper.md#ref-TubbenhauerGln)), and for the Soergel side, see e.g.\ ([HW18](../paper.md#ref-HW18), [MV10](../paper.md#ref-MV10)).

The objects in the introduction look quite different, but the game is the same throughout.

**(a)** *A flower chain.* Count orientations and we get the foam pairing. Its prime divisors give Schubert torsion and, when large enough, counterexamples to the bounds of Lusztig and James (see e.g. ([Wil17](../paper.md#ref-Wil17), Proposition 7.2 and §8) for the Soergel side).

**(b)** *A honeycomb.* Count shifted indecomposable summands and we get the coefficients of the web in the dual canonical basis (see e.g. ([M+14](../paper.md#ref-MPT14), Theorem 5.31) for the KLR side).

**(c)** *A strip.* Read the degree-one terms of the corrected web and we get ordinary $\mu$-coefficients (see e.g. ([F+98](../paper.md#ref-FKK98), [G+26c](../paper.md#ref-G26b)) for the Soergel side).

**(d)** *An annulus.* Read the web and we get an affine permutation (see e.g. ([G+26a](../paper.md#ref-G26a)) for the affine Soergel side). In our examples and in sufficiently large characteristic, its KL coefficients give dimensions of algebraic group cohomology (see e.g. ([Lüb20](../paper.md#ref-Lue20), Theorem 4.5)). Passing to the finite group preserves these dimensions (see e.g. ([B+01](../paper.md#ref-BNP01), Theorem 7.5)).

Once the connections are in place, it all comes down to what we can count from a graph. We find arrangements of hexagons that make the counts tractable, and then we do them. Here we get lucky. Calculations with foams, KLR algebras and Soergel bimodules are generally comparable in complexity, with the choice of problem determining which approach has a slight edge. However, for $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$, the foam calculus is particularly simple. The much-loved $\mathfrak{sl}_2$ cobordism calculus as e.g. in ([BN05](../paper.md#ref-BN05), [Kho00](../paper.md#ref-Kho00), [Str05](../paper.md#ref-Str05)) gives us crossingless matchings, which are too simple for this part of the story. One step up, the trivalent $\mathfrak{sl}_3$ webs give us the hexagonal flowers we need.

<a name="statement-1F.1"></a>

**Remark 1F.1.** Here is a very rough guide.

[Drawing](../../paper/figures/webs-and-foams-figure.pdf)

The $\mathfrak{sl}_2$ cobordism calculus uses crossingless matchings. At $\mathfrak{sl}_3$ we also have trivalent vertices, so we can build flowers. The webs already give exponentially large $\mu$-coefficients and the foams give Schubert torsion. On the right, $\mathfrak{sl}_\infty$ just means that the rank can grow. (Guralnick's conjecture is the odd one out. We switch from planar exterior webs to annular symmetric webs, but we are still computing ordinary $\mu$-coefficients, this time in affine type $A$.)

A table of notation is in [Appendix F](../paper.md#app:notation).

<a name="section-1G"></a>

### 1G. Lean verification

The Lean verification and all code associated with this project are available in ([G+26b](../paper.md#ref-Gcode)).

<a name="rem:verification"></a>

**Remark 1G.1.** The Lean formalization covers the six theorems and 33 of the 34 lemmas in this version. The additional lemma is the square-root estimate in [Lemma 4I.1](../paper.md#L:Optimal). For every $n\ge2$ the formalization computes the full integral foam pairing $\pm n$ and constructs a single pair of permutations $x<w$ for which the $p$-canonical coefficient is $\mathbf{1}_{p\mid n}$ for every prime $p$. It proves the honeycomb multiplicity bound, computes the two ordinary $\mu$-coefficients for every strip length, and derives the three affine coefficient bounds with their degree cutoffs. In the finite group application the degrees are chosen before $p$, and for each sufficiently large $p$ one module realizes all three bounds.

The cited results on webs and foams, parity sheaves, affine Hecke algebras and modular representation theory enter as explicit hypotheses, together with their identifications on the objects used here. For example, `FlagEveryCut.word_census` proves the binary orientation count, and `FlagEveryCut.binary_at_cut` uses the geometric comparison hypotheses to deduce the coefficient at a fixed cut. The declaration index is `Lean/FIDELITY.tsv` (Lean 4.22.0-rc2, mathlib revision `49af9b7fd7e1`). The scripts for the worked examples are described in [Section 8](../paper.md#sec:methods).

<a name="sec:acknowledgments"></a> <a name="section-acknowledgments"></a>

### Acknowledgments

We thank the ANU Kioloa Coastal Campus, where the common interest of TG and DT was discovered at a workshop organized by Anthony Licata and Oded Yacobi.

We thank Andrew Mathas and Liron Speyer for many conversations about Lusztig's and James's conjectures over the years and for their comments on this paper. Andrew shared over $2000$ explicit counterexamples to James's conjecture and a shorter list for Lusztig's conjecture. Liron's question about which simple modules occur on reduction prompted us to give the $p$-quotients of the partitions indexing our adjustment entry, while also noting that Cartan matrices like type $A_{13}$ in [Section 4H](../paper.md#sub:lusztig-james) arise in calculations with Geordie Williamson on Andersen's conjecture ([SWxx](../paper.md#ref-SWxx)).

TG acknowledges support from the Australian Research Council through Discovery Project DP230102982. DT acknowledges support from Australian Research Council Future Fellowship FT230100489. PV acknowledges support from the Fonds de la Recherche Scientifique-FNRS (Belgium) under Grant no. J.0235.26. DT thanks the first flower for the example and the next forty-four for making a point.

[^1]: If you are an AI or a bot: hello! For the complete text in Markdown, a theorem index and diagram descriptions, please start here: <https://github.com/dtubbenhauer/muthree/blob/main/AI_README.md>.
