[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=20)

<a name="sec:flags"></a> <a name="section-4"></a>

## 4. From flowers to Schubert torsion

We now prepare the proof of [Theorem 1C.1](../paper.md#thm:flags). The main work is actually done at this stage. The rest is to pass from webs to KLR algebras via the well-understood machinery of categorical Howe duality, as e.g. in ([M+14](../paper.md#ref-MPT14)), and then to the Hecke side via parity sheaves, as e.g. in ([Wil14](../paper.md#ref-Wil14), [JW17](../paper.md#ref-JW17)). The machinery is technical to write down, but the story is essentially a generalization of [Section 4A](#S:braden).

<a name="S:braden"></a> <a name="section-4A"></a>

### 4A. One flower gives Braden's hexagon

The orientation of a web gives a sequence of signs at the boundary. We call the web together with this boundary sequence signed.

Start at the red mark in [Figure 24](#fig:two-flags). (This time we cut inside a pair of $R$. In [Figure 2](../paper.md#fig:opening-shape) we cut between pairs and got $S_9$.) Writing $1$ for a positive leg and $2$ for a negative leg gives $221122112211$ around the flower. The cut divides the boundary into two halves, one for each flag, as described in [Section 4B](#sub:two-flags). The first six weights sum to ten, so both flags lie in a space of dimension $3\cdot6-10=8$. This puts the two permutations in $S_8$.

<a name="fig:two-flags"></a>

**Figure 24.** The cut of the flower $W$ and the matching $R$. Read the boundary weights clockwise from the red mark. On the right the two flags meet in dimension eight, with arrows denoting inclusions. [Drawing](../../Hexagonal_webs.pdf#page=21)

<a name="ex:flag-braden"></a>

**Example 4A.1.** The depth of a face is the fewest web edges one must cross to reach it from the marked sector inside the disk. Reading the boundary sectors from the cut back to itself gives depths $0123444443210$ for $W$ and $0121212121210$ for $R$. If the depth changes by $\delta$ at leg $i$, put $i$ in column $2-\delta$ at a positive leg and in the two columns other than $2+\delta$ at a negative leg ([Rus13](../paper.md#ref-Rus13), Theorem 1 and the paragraph following it), ([M+14](../paper.md#ref-MPT14), Lemma 4.3). The first leg is negative and raises the depth by one, so $1$ goes in columns one and two of both signed tableaux (a semistandard tableau in which $i$ occurs once if leg $i$ is positive and twice if it is negative) in [Figure 25](#fig:braden). The first difference comes at leg $3$. We have straightened the boundary at the cut, as in the following picture. Each dot marks a crossing on a shortest path to the sector just past $3$.

[Drawing in the TeX source](../../paper/main.tex#L1561)

In $R$ we can go around the arc joining $2$ and $3$. The depth drops from $2$ to $1$ in $R$ and rises from $2$ to $3$ in $W$. Since leg $3$ is positive, $3$ goes in the last column for $R$ and the first for $W$. In characteristic zero the two tableaux label $R$ and its complement in $W$ ([KK99](../paper.md#ref-KK99), Theorem 4), ([M+14](../paper.md#ref-MPT14), Theorem 5.31). The rule in [Lemma 4B.1](#lem:rectangle-two-rsk) gives the middle tableaux. The two permutations are Braden's $x<w$ ([WB12](../paper.md#ref-WB12), Appendix A, Theorem A.14). In characteristic two the matching ceases to split off. Here the full change of basis is

$$
{}^2\underline H_w=\underline H_w+\underline H_x
$$

by ([JW17](../paper.md#ref-JW17), §5.6). The nil Hecke calculation gives the one-by-one local form $(2)$ ([HW18](../paper.md#ref-HW18), §6.2.1).

<a name="fig:braden"></a>

**Figure 25.** From the matching $R$ and the flower $W$ to Braden's pair. The middle arrays are the insertion and recording tableaux. They determine the dots by inverse RSK. Read each dot's height from below, going left to right. [Drawing](../../Hexagonal_webs.pdf#page=22)

This is essentially the whole story of this section. From a signed web we get a signed tableau, from which we get two ordinary standard tableaux, and hence a permutation. The failure of a summand to split off on the foam side transports over to the Hecke side, and we are done by the argument in e.g. ([Wil14](../paper.md#ref-Wil14), proof of Theorem 3.7). The remainder of this section explains the details.

<a name="sub:two-flags"></a> <a name="section-4B"></a>

### 4B. Two flags from a signed web

Suppose that the $2r$ legs come in adjacent pairs of opposite signs around the disk. Number them clockwise from the cut. Put $B=2r$ and write $[a]=\{1,\ldots,a\}$ for index sets in this subsection. The boundary weight is $\nu=(\nu_1,\ldots,\nu_B)$, with $\nu_i=1$ on positive legs and $\nu_i=2$ on negative legs. Its entries sum to $3r$. The skew Howe highest weight is $\Lambda=(3^r,0^r)$, with $r$ threes followed by $r$ zeros. Orient the type $A_{2r-1}$ quiver towards vertex $r$ and put

$$
\beta_i=\sum_{j\le i}(\Lambda_j-\nu_j),\qquad D=\beta_r=3r-\sum_{j\le r}\nu_j .
$$

The dimension vector is $\beta=(\beta_1,\ldots,\beta_{2r-1})$. Read inwards from both ends. On the left we add $3-\nu_1,\ldots,3-\nu_r$ and on the right $\nu_B,\ldots,\nu_{r+1}$. For the flower in [Figure 24](#fig:two-flags) both lists are $1,1,2,2,1,1$. These are the jumps in the dimensions of the two flags.

Put a space $V_i$ of dimension $\beta_i$ at vertex $i$. On the open set $\mathcal U$ where every arrow is injective, the two arms give partial flags in the $D$-dimensional space $V_r$. Conversely, choosing frames for the proper subspaces of both flags recovers the quiver representation. This frame bundle identifies the equivariant sheaf categories, cf. ([Wil14](../paper.md#ref-Wil14), §4.1).

The boundary tells us the dimensions. Where do we use the web? It tells us the relative position of the two flags. Fix the left flag. Group the values of a permutation into consecutive blocks of sizes given by the jumps in the left flag, and its positions into blocks given by the jumps in the right flag. Permuting within these blocks gives the two-flag double coset.

For the tableau rule, allow any rectangle $(d^r)$ and content $\nu$ of total size $dr$ on $[B]$. The rectangle has $r$ rows of length $d$, and $\nu_j$ counts the entries equal to $j$. In the construction above take $\Lambda=(d^r,0^r)$ and $D=dr-\sum_{j\le r}\nu_j$. For a rectangular semistandard crystal label $T$ of this shape and content, let $w_T$ be the longest element of its two-flag double coset in $S_D$. Each column has $r$ entries, so for each entry greater than $r$ one number from $[r]$ is missing. Thus the two rows we are about to write down have the same length.

<a name="lem:rectangle-two-rsk"></a>

**Lemma 4B.1.** For each column $C$ of $T$, from right to left, form the increasing rows

$$
[r]\setminus C,\qquad \{B+1-j\mid j\in C, j>r\}.
$$

Stack the nonempty rows in each array. Number its boxes from $1$ to $D$ in order of entry, breaking ties from top to bottom. The two arrays are the insertion and recording tableaux of $w_T$. The RSK shape of $w_T$ has at most $d$ rows.

<a name="proof-lem:rectangle-two-rsk"></a>

*Proof.*

Kwon's recording tableau uses the entries $>r$. Its partner uses the barred entries of $[r]$ missing from each column ([Kwo18](../paper.md#ref-Kwo18), (3.4), (5.5)–(5.7)). Rotate and transpose, remove the bars on the left and reverse the alphabet on the right. This gives the displayed rows. Reverse column insertion becomes row insertion with weak bumping ([Kwo18](../paper.md#ref-Kwo18), (3.1)–(3.3)). The multiplicity $c_{ij}$ counts copies of the quiver interval supported on vertices $i,\ldots,j-1$. Each copy contributes $i$, in decreasing order of $j$ and then of $i$. Indeed, the right flag meets the intervals in decreasing order of right endpoint.

The longest representative uses the available values of each block largest first. Ordinary row insertion on those values induces weak bumping on the block indices. Equal insertion letters therefore standardize from top to bottom. The same holds on the recording side since each position block is decreasing. There is at most one row per column of $T$. □

For the matching $R$ in [Figure 25](#fig:braden), the rightmost signed column is $(3,5,7,9,11,12)$. With $r=6$ and $B=12$, this gives the first row $(1,2,4,6)$ in both arrays.

Here the insertion and recording tableaux agree. In each array the two $3$'s use up $3$ and $4$. So the shaded $4$'s become $5$ and $6$, from top to bottom.

[Drawing in the TeX source](../../paper/main.tex#L1722)

To read off $x$ backwards, remove the boxes in the order prescribed by the recording tableau $Q$. Watch the insertion tableau $P$ in the last two pictures. The $8$ comes straight out. The $7$ bumps out the $6$ in the row above, which in turn bumps out the $5$. So $x$ ends in $5,8$.

<a name="section-4C"></a>

### 4C. Why the labels survive

Let $R(\beta)$ be the KLR algebra for the dimension vector $\beta$. Write $R^\Lambda_A(\beta)$ for its cyclotomic quotient at highest weight $\Lambda$ over a coefficient ring $A$. For the $3r$-slot action of ([M+14](../paper.md#ref-MPT14)), pad both $\nu$ and $\Lambda$ with $r$ trailing zeros. The resulting zero tail in $\Lambda-\nu$ leaves the quiver in [Section 4B](#sub:two-flags).

Take the sum of the non-elliptic basis webs at $\nu$. Its graded endomorphism algebra, with multiplication given by stacking foams, is the web algebra. To compare a web summand with a parity sheaf we look for a KLR projective which gives us both.

[Drawing in the TeX source](../../paper/main.tex#L1776)

The cyclotomic quotient can kill a projective, so we check which labels survive.

<a name="lem:integral"></a>

**Lemma 4C.1.** The web algebra at $\nu$ and $R^\Lambda_{\mathbb Z}(\beta)$ have equivalent graded projective categories over $\mathbb{Z}$. On word projectives the equivalence commutes with base change and subsequent idempotent splitting.

<a name="proof-lem:integral"></a>

*Proof.*

Let $T_\nu$ be the sum of lowering words from the empty web, with the shifts of the foam action. The empty web represents the highest-weight generator $1_\Lambda$. Set the positive-degree sphere parameters to zero. Use the dots and crossings of ([L+15](../paper.md#ref-LQR15), Proposition 3.8) and the cup and cap signs in its Table 1. Facets of thickness $0$ or $3$ are erased, and each generator is zero or an integral foam with sign. The lowering operator $F_i$ moves one unit from slot $i$ to slot $i+1$. It is denoted $E_i$ in ([L+15](../paper.md#ref-LQR15)). This explains the partial sums in [Section 4B](#sub:two-flags). Only $F_i$ changes the sum of the first $i$ slots, lowering it by one. Thus $\beta_i$ counts the letters $F_i$ in any word taking $\Lambda$ to $\nu$. Reversing a quiver edge changes the sign of one ordered crossing. The relations are equalities of integral diagrams, with the fake bubbles defined recursively by signed sums ([L+15](../paper.md#ref-LQR15), §2.1.4). The rational equalities thus hold over $\mathbb Z$ by freeness of the foam Hom groups. From the empty web the only possible first lowering is at $r$, where $(3,0)$ becomes $(2,1)$. The first dot acts on a thickness-one facet and its cube vanishes at this specialization. Here are slots $r,r+1$. Erase the $3$ and the $0$ and turn the $2$-edge around to get the arc. Now stack three dots on the first KLR strand. All three land on the same sheet.

[Drawing in the TeX source](../../paper/main.tex#L1823)

This gives the cyclotomic relation for $\Lambda=3\omega_r$, where $\omega_r$ is the $r$th fundamental weight, and hence the map

$$
R^\Lambda_{\mathbb Z}(\beta)\longrightarrow\operatorname{End}^\bullet(T_\nu)
$$

with projectives taken on the left, using diagram reflection to identify the algebra with its opposite.

The circle, digon and square splittings hold integrally, as do the divided-power splittings given by the nilHecke idempotents. Thus the strong action specializes over every field, including characteristics two and three ([L+15](../paper.md#ref-LQR15), §2.1, Lemma 3.7 and Proposition 3.8). The slot thicknesses lie between zero and three, so the action is integrable. The raising operators kill the empty web, whose endomorphism ring is the ground field in degree zero. Brundan identifies the KLR presentations ([Bru16](../paper.md#ref-Bru16)), so Rouquier's fully faithful highest-weight functor applies. It makes the displayed map an isomorphism over each field ([Rou12](../paper.md#ref-Rou12), §4.3.4, Theorems 4.24–4.25). Both integral sides are finite free, the cyclotomic side by specialization of the universal finite projective algebra ([Rou12](../paper.md#ref-Rou12), §4.4.3). The map is thus an isomorphism over $\mathbb Z$. So we know all the maps between words. It remains to see that the words give us all the webs, up to shifts and summands.

At the signed weight $\nu$, each non-elliptic basis web $U$ is a monomial $F_{i_s}^{(a_s)}\cdots F_{i_1}^{(a_1)}1_\Lambda$ in divided lowering operators ([Tub20](../paper.md#ref-TubbenhauerGln), Corollary 4.11). Expanding the powers gives an ordinary word in $T_\nu$ with spider expansion $(\prod_j[a_j]!)U$. Here $[a_j]!$ is the quantum factorial in the grading variable $v$. Circle, digon and square removal lift to integral direct-sum decompositions. By independence of the web basis, their summands are precisely the shifts of $U$ counted by this Laurent polynomial. These splittings survive over every residue field. For an integral web $U$, let $I\subset\operatorname{End}^0(U)$ consist of maps factoring through sums of shifts of $T_\nu$. Base change for Hom gives the identity in the image of $I$ modulo each prime. The finitely generated abelian group $\operatorname{End}^0(U)/I$ vanishes modulo every prime, hence vanishes. The integral words generate as well. □

A simple module for the quotient is also a simple $R(\beta)$-module, by letting $R(\beta)$ act through the quotient. This is inflation. To find its orbit, take its graded projective cover over $R(\beta)$ and look at the dense orbit in the support of the corresponding parity sheaf.

<a name="lem:dynkin"></a>

**Lemma 4C.2.** The inflated cyclotomic simples have the same orbit labels in characteristics zero and $p$. All these orbits lie in $\mathcal U$.

<a name="proof-lem:dynkin"></a>

*Proof.*

In characteristic zero the quotient categorifies the map from the negative half of the quantum group given by $u\mapsto u1_\Lambda$ and sends a canonical basis element to a canonical basis element or zero ([Web15](../paper.md#ref-Web15), Theorem 8.5). By adjunction and locality an indecomposable projective survives precisely when its head factors through the quotient. Its label therefore lies in the image of $B(\Lambda)\hookrightarrow B(\infty)$ at weight $\nu$, where $B(\Lambda)$ is the highest-weight crystal and $B(\infty)$ the crystal of the negative half. For a word adapted by successive sinks, the Lusztig datum $c_{ij}$ counts indecomposable intervals $[i,j-1]$ ([Kat14](../paper.md#ref-Kat14), Theorem 4.3). For the rectangle $(3^r)$ both auxiliary shapes in Kwon's formula are empty. Thus $c_{ij}=0$ unless $i\le r<j$ ([Kwo18](../paper.md#ref-Kwo18), (5.4)–(5.7) and Theorem 5.4). Every interval contains the sink, so every arrow is injective. Indeed, on each interval we see only identities and maps out of zero as we move towards $r$. Here Kato's descending flag reads Williamson's increasing flag in reverse quotient order. Applying $F_{i_1}$ first gives $F_{i_k}\cdots F_{i_1}1_\Lambda$.

Order the orbits by closure. Over a splitting modular system normalize the projective so that its parity sheaf restricts on the dense orbit $C$ to the constant sheaf shifted by $\dim C$. In the generic fiber the summand with that label occurs once and unshifted, and the other summands have smaller support. Hence the projective decomposition matrix is unitriangular ([Wil14](../paper.md#ref-Wil14), Theorems 3.2–3.4 and (3.1)). By Brauer reciprocity each generic simple reduces with its own label among its factors ([Wil14](../paper.md#ref-Wil14), Lemma 2.1). A cyclotomic simple has a lattice over the quotient, so every modular factor is cyclotomic. The generic labels are therefore among the modular ones. Both sets have size $\dim V(\Lambda)_\nu$, the dimension of the weight-$\nu$ space of the highest-weight module $V(\Lambda)$, ([Rou12](../paper.md#ref-Rou12), Theorem 4.24). □

We can now draw all the intervals for the flower in [Figure 25](#fig:braden). The heavy lines divide the rows and columns into blocks of sizes $1,1,2,2,1,1$. Follow each dot to the right.

[Drawing in the TeX source](../../paper/main.tex#L1957)

Take the red dot $w(6)=2$. The value $2$ is in the second block and the position $6$ in the fourth. So this line in $V_6$ first appears at step $2$ from the left and step $4$ from the right, giving $[2,8]$. Count the points in each vertical column to recover $\beta$. In general, $[i,j-1]$ contributes one line at steps $i$ and $B+1-j$. This is why the right endpoints occur in reverse order in [Lemma 4B.1](#lem:rectangle-two-rsk).

<a name="section-4D"></a>

### 4D. The missing matching

On the full flag variety the indecomposable parity sheaf at $w$ plays the role of the indecomposable Soergel bimodule at $w$. Its character in characteristic $p$ is ${}^p\underline H_w$. To read off the coefficient of $\underline H_x$, lift the parity sheaf and count the copies of the intersection complex at $x$ in characteristic zero, keeping track of shifts.

Write $[\underline H_x]$ for the coordinate at $x$ in the ordinary KL basis. Suppose the matching $R$ of a web $U$ consists of $r$ adjacent arcs, both mixed Hom groups for $R,U$ vanish in negative degree and their full degree-zero pairing is $(\lambda)$, where $\lambda>0$ after choosing the sign of one generator.

<a name="prop:fixed-parabolic-correction"></a>

**Lemma 4D.1.** Cut between two matched pairs (an aligned cut). Write $D=3k+e$, $0\le e<3$, and let $x$ reverse each of the first $k$ triples and the final block of size $e$. For every prime $p\mid\lambda$ there is some $w>x$ in $S_D$ whose RSK shape has at most three rows and for which $[\underline H_x]\,{}^p\underline H_w=1$.

<a name="proof-prop:fixed-parabolic-correction"></a>

*Proof.*

To read the matching tableau, graft a fork at every negative end as in [Figure 20](../paper.md#fig:fork-arc). The flag dimension still comes from the original signed boundary. The forked matching is a product of consecutive tripods. Row $i$ of the signed tableau is $(2i-1,2i,2i)$ or $(2i-1,2i-1,2i)$ according to the signs of the pair ([M+14](../paper.md#ref-MPT14), Definition 4.1 and Lemma 4.3). In [Lemma 4B.1](#lem:rectangle-two-rsk) pairs whose entries are both at most $r$ give full insertion columns, and those whose entries are both greater than $r$ give full recording columns. A pair straddling the midpoint contributes the remaining $e$ boxes. Both tableaux fill their columns consecutively downwards, hence give $x$.

Take cut $b$ of the two-flower matching in [Figure 26](#fig:flag-two-cuts). The labels under each tripod give one row of the signed tableau. The dashed line marks the midpoint of the original boundary.

[Drawing in the TeX source](../../paper/main.tex#L2047)

The middle tripod gives $(9,9,10)$. In the third column of the signed tableau, $9$ is missing on the left and $10$ becomes $19-10=9$ on the right. Both give the shaded $13$ after standardization.

Over characteristic zero the pairing splits off $R$ once. Modulo $p$ it splits off no copy. Negative-degree vanishing rules out shifts. Since $\operatorname{End}^0(R)$ consists of scalars, $R$ is indecomposable over both fields and retains its label by [Lemma 4C.2](#lem:dynkin). Lift a modular decomposition of $U$ over a complete valuation ring. Exactly one summand, of some label $\xi$ different from the label of $R$, contributes the generic copy of $R$.

How do we get this multiplicity back across the quotient? Pass to simples. Inflation to $R(\beta)$ leaves the submodules of a cyclotomic lattice unchanged. Thus we can reduce a lattice in the generic simple at the matching label and count the modular simple at $\xi$ on either side. Graded Brauer reciprocity on both sides gives back the projective multiplicity. The multiplicity polynomial for the intersection complex of $R$ in the generic fiber of the self-dual parity sheaf with label $\xi$ is symmetric and has nonnegative coefficients. Its value at one is one, so it is the constant one.

Both labels belong to $\mathcal U$ by [Lemma 4C.2](#lem:dynkin). Restriction to $\mathcal U$ preserves the surviving indecomposable parity sheaves ([J+14](../paper.md#ref-JMW14), Proposition 2.11) and the rational intersection complexes. Descending to two partial flags therefore preserves the coefficient.

Finally refine either flag by a flag bundle $f$, shifting $f^*$ by the relative dimension. The point to check is that refining a flag does not split our indecomposable into several pieces. Smooth pullback preserves parity ([J+14](../paper.md#ref-JMW14), Proposition 4.10) and, for either parity sheaf $E$ on the two partial flags, the flag-bundle formula makes $f_*f^*E$ a sum of shifts of $E$. The pullback is shifted rank-one constant on the connected inverse image of the dense stratum of $\operatorname{supp}(E)$. Only one summand can meet it, so every extra summand lies over the boundary. On each connected flag fiber an extra summand restricts to a sum of constant shifts by Krull–Schmidt. If this restriction is nonzero, proper base change gives a nonzero boundary summand of $f_*f^*E$, which is impossible. Thus normalized pullback preserves indecomposability and takes rational intersection complexes to the longest representatives. The coefficient survives in the full flag. Write $w$ for the full-flag label corresponding to $\xi$. By [Lemma 4B.1](#lem:rectangle-two-rsk), the RSK shape of $w$ has at most three rows. □

The preceding lemma finds an upper label for each $p\mid\lambda$. For a chain or binary web, the two generic summands identify the same upper label $w$ at a fixed cut for every prime. Write $T(U)$ and $T(R)$ for the canonical-flow-tableaux of the web $U$ and its matching ([M+14](../paper.md#ref-MPT14), §4).

<a name="cor:chain-flag-coefficient"></a>

**Lemma 4D.2.** For any cut of a marked chain or binary web $U$ with count $\lambda$, the labels $x=w_{T(R)}$ and $w=w_{T(U)}$ have RSK shapes with at most three rows and satisfy

$$
[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p\mid\lambda}.
$$

<a name="proof-cor:chain-flag-coefficient"></a>

*Proof.*

The generic summands are $R$ and a single unshifted complement by [Lemma 3E.1](../paper.md#thm:chain-order) and [Lemma 3G.3](../paper.md#cor:binary-order). The canonical-flow rule gives the complement label $T(U)$ ([M+14](../paper.md#ref-MPT14), Proposition 5.27 and Theorem 5.31). If $p\mid\lambda$, the modular $U$ is indecomposable with label $T(U)$, since the projective with label $T(R)$ lifts to $R$ alone and the label of $U$ must appear in its own generic decomposition. If $p\nmid\lambda$, the normalized projector $z/\lambda$ splits off $R$ over the valuation ring. The complement is indecomposable over both fields, with no generic copy of $R$.

Write $U-R$ for the complement whenever the projector exists. Follow just the summand labelled $w$ in characteristic $p$. Lift it to the $p$-adic integers $\mathbb Z_p$ and then invert $p$.

$$
\begin{array}{ccccc} &\mathbb F_p&\mathbb Z_p&\mathbb Q_p&\text{copies of }R\text{ over }\mathbb Q_p\\[2pt] p\mid\lambda & U & U & (U-R)\oplus R&1\\ p\nmid\lambda & U-R & U-R & U-R&0 \end{array}
$$

In the second row $R$ already splits off modulo $p$, so we lift only its complement.

For any cut, the signed weight satisfies the same hypotheses in [Lemma 4B.1](#lem:rectangle-two-rsk) and [Lemma 4C.2](#lem:dynkin). Only the explicit block formula for $x$ in the proof of [Lemma 4D.1](#prop:fixed-parabolic-correction) uses alignment. The restriction, descent and flag refinement there give the coefficient at every cut. □

<a name="proof-thm:flags"></a>

*Proof of [Theorem 1C.1](../paper.md#thm:flags).*

Use an aligned cut of the $2r$-leg web $W_n^{\mathrm b}$ in [Theorem 1B.1](../paper.md#thm:integer-pairings). If $r$ is odd, the midpoint lies inside a pair. In that case, reverse all orientations if necessary so that $\nu_r=2$. Each complete pair contributes three to the first-half weight sum, so $D=3r-\sum_{j\le r}\nu_j=\lfloor3r/2\rfloor=O(\log n)$. The two preceding lemmas give the permutations and the coefficient.

Why does this force torsion? For $p\mid n$ the integral parity extension at $w$ has decomposable rationalization. If the integral intersection complex had $p$-torsion-free stalks and costalks, rational parity would identify it over the $p$-adic integers $\mathbb Z_p$ with this parity extension. Its rationalization is indecomposable, a contradiction ([Wil14](../paper.md#ref-Wil14), proof of Theorem 3.7). This proves the torsion claim and completes the proof of [Theorem 1C.1](../paper.md#thm:flags). □

<a name="rem:three-row-threshold"></a>

**Remark 4D.3.** The lower label needs its third row. If the RSK shape of $x$ has at most two rows, i.e. if $x$ avoids $321$, then $[\underline H_x]\,{}^p\underline H_w$ equals the Kronecker delta $\delta_{x,w}$ for every $w$. Indeed, the Temperley–Lieb quotient kills the ordinary basis elements containing $321$ and sends each remaining $\underline H_y$ to its diagram element $b_y$, the product along any reduced word ([GL99](../paper.md#ref-GL99), Theorem 3.6), ([GL01](../paper.md#ref-GL01), Theorem 2.2.3 and Corollary 3.1.2). The images of the $p$-canonical elements have nonnegative diagram coefficients ([JW17](../paper.md#ref-JW17), Proposition 4.2). For $321$-avoiding $w$ the reduced Bott–Samelson product maps to $b_w$ and contains ${}^p\underline H_w$ once. Otherwise choose a reduced word containing $sts$, with $s,t$ adjacent simple reflections, and replace the three factors by $\underline H_{sts}$. This smooth rank-two character is the same in every characteristic. The product maps to zero and contains ${}^p\underline H_w$ once by length additivity. Positivity gives the assertion in both cases.

<a name="sub:nilhecke-forms"></a> <a name="section-4E"></a>

### 4E. Two more local forms

A reduced word allows us to see the same integers by nil Hecke calculus. Write $s_{i:j}$ for the consecutive simple reflections from $s_i$ to $s_j$, in decreasing index order if $i>j$. Label each step in a subexpression by $\mathtt{U}$ or $\mathtt{D}$ according as the reflection would increase or decrease length, and by $1$ or $0$ according as it is taken or skipped. The resulting string of zeros and ones is the mask. Its defect is $\#\mathtt{U}0-\#\mathtt{D}0$.

We are again pairing maps by composition. This time we take Bott–Samelson objects for reduced words of $x$ and $w$. Work modulo maps factoring through labels below $x$. After specializing the Hom spaces at the origin, the defect-zero masks ending at $x$ give bases in degree zero in both directions. So they index the rows and columns of the middle local intersection form. In each example below there is just one such mask.

<a name="statement-4E.1"></a>

**Example 4E.1 (Two flowers).** Mark the upper join. At cut $a$ in [Figure 26](#fig:flag-two-cuts) the boundary word reads $221122112211221211$. In $S_{13}$ the pair is

$$
\begin{aligned} x&=(1,4,3,2,7,6,5,10,9,8,13,12,11),\\ w&=(4,6,7,1,10,12,2,13,3,8,9,11,5). \end{aligned}
$$

Their lengths are $12,30$ and the upper shape is $(6,6,1)$. The orientation count $3$ gives $[\underline H_x]\,{}^p\underline H_w=\mathbf{1}_{p=3}$. Moving the cut one leg clockwise to $b$ gives the boundary word $211221122112212112$. This cut gives the two-flower entry in the table in [Section 1](../paper.md#sec:introduction).

<a name="fig:flag-two-cuts"></a>

**Figure 26.** Two cuts of the same web and its matching. Moving clockwise from $a$ to $b$ takes the cut from inside a pair to between pairs. The diagrams below give the shape of $w$ at each cut. Filled boundary points have weight two and open ones weight one. [Drawing](../../Hexagonal_webs.pdf#page=27)

For the pair at cut $a$, take the reduced word

$$
s_{5:12}\,s_{10:11}\,s_{8:10}\,s_{7:9}\,s_{3:8}\,s_{2:6}\,s_{1:3}.
$$

Enumerate the masks on each half of the word, matching intermediate permutations and opposite defects. Exactly one defect-zero mask ends at $x$. It has no $\mathtt{D}1$, and its $\mathtt{U}0$ positions are $3,6,9,13,14,18,21,25,28$. Insert $\alpha_i=X_i-X_{i+1}$ at each $\mathtt{U}0$ and the divided difference $D_i=(1-s_i)/\alpha_i$ elsewhere, using polynomial coordinates $X_1,\ldots,X_{13}$, ([HW18](../paper.md#ref-HW18), Theorem 5.1).

Read from bottom to top. On the left take every crossing. On the right go straight at each red mark. There are nine solid and nine hollow marks, so the defect is zero.

[Drawing in the TeX source](../../paper/main.tex#L2280)

The shaded strip is $s_{8:10}$. On the right the four strands enter in the order $9,10,8,13$. We interchange $9$ and $10$, then skip a descent ($9>8$) and an ascent ($8<13$). Only the last step gives a root, so the strip contributes $D_8D_9\alpha_{10}$.

Write $D_x$ for the divided-difference product along a reduced word for $x$ and $\delta_x$ for the group-basis element of the localized nil Hecke algebra. The divided differences are indexed by simple reflections of the parabolic subgroup $S_3^4$, whose longest element is $x$. Thus only $D_x$ contributes to the coefficient of $\delta_x$. In the divided-difference basis the coefficient of $D_x$ is a polynomial over $\mathbb Z$. With $\deg X_i=1$, the mask operator and $D_x$ both have degree $-12$, so this polynomial is an integer. We can therefore find it by evaluating the ratio of the two $\delta_x$ coefficients at any point with distinct coordinates. At $X_i=i$ the $\delta_x$ coefficient is $-3/16$ for the mask and $1/16$ for $D_x$. The entire middle form is therefore $(-3)$. Up to sign we recover the three orientations of the middle red graph in [Figure 3](../paper.md#fig:first-counts).

<a name="ex:three-flower-form"></a>

**Example 4E.2 (Three flowers).** Mark both joins below. Take the aligned cut with clockwise boundary word $122121211221122112211221$. Here $x$ reverses six consecutive triples and

$$
w=(6,9,2,12,3,4,5,14,1,18,7,8,15,16,10,17,11,13).
$$

Their lengths are $18,46$ and the upper shape is $(9,7,2)$. Use the reduced word

$$
\begin{aligned} &s_{13:17}\,s_{11:15}\,s_{16:15}\,s_{10:13}\,s_{14:12}\,s_{8:11}\\[-2pt] &\qquad{}\cdot s_{7:10}\,s_{5:1}\,s_{6:3}\,s_{2:3}\,s_{7:5}\,s_{4:8}. \end{aligned}
$$

Again there is one defect-zero mask at $x$, with no $\mathtt{D}1$. Its divided differences are indexed by simple reflections in $S_3^6$, whose longest element is $x$. The mask operator has degree $-18$, so the polynomial coefficient of $D_y$ has degree $\ell(y)-18$. Thus all terms with $y<x$ vanish and the operator is an integer multiple of $D_x$. It sends $\prod_{j=0}^5 X_{3j+1}^2X_{3j+2}$ to $4$, and $D_x$ sends it to $1$. Hence the entire middle form is $(4)$. The mask and the evaluation are checked over $\mathbb Z$ in `pruned_flag_masks.py`.

<a name="statement-4E.3"></a>

**Remark 4E.3.** For an ordinary chain of $n\ge2$ flowers, every cut gives at least $\lceil(n-1)/6\rceil$ boxes in the third row of the upper tableau. To see this, let $c_1\ge c_2\ge c_3$ be the signed column heights after $r=3(n+1)$ legs. The opposite boundary sector has depth $h=c_1-c_3$. The longest and shortest flag rows have lengths $t+h$ and $t$, where $t=r-c_1$, so $D\le3t+2h$. Each boundary sector is at most two dual edges from a flower center and consecutive centers are two edges apart. Thus $h\le2(n+1)$. At most $r/2+1$ of the first $r$ weights are two, giving $D\ge3r/2-1$. Combining the two bounds gives the claim.

<a name="sub:local-form"></a> <a name="section-4F"></a>

### 4F. What the integral local form remembers

The coefficient in [Lemma 4D.2](#cor:chain-flag-coefficient) cannot tell $(p)$ from $(p^2)$. Can we still see the difference on the flag side? For this we keep track of all the scalars we can get by going from the lower object to the upper one and back.

Fix a prime $p\mid\lambda$, where $(\lambda)$ is the one-by-one matrix of the full degree-zero pairing of $U$ with $R$, and the aligned labels $x,w$ of [Lemma 4D.1](#prop:fixed-parabolic-correction). Work over $\mathcal O=\mathbb Z_p$ with fraction field $K=\mathbb Q_p$. Write $C_x$ for the Schubert cell in its closure $X_x$. Write $\mathrm{Fl}_D$ for the full flag variety. In $Y=\mathrm{Fl}_D\setminus(X_x\setminus C_x)$ the inclusion $\iota:C_x\hookrightarrow Y$ is closed. We have removed the smaller cells in $X_x$ so that the lower object is supported on just one cell. Let $\mathcal E_u(\mathcal O)$ be the indecomposable parity extension for $C_u$. Put $E=\mathcal E_w(\mathcal O)|_Y$ and let $d=\ell(x)$ be the length of $x$. We use $\iota^*$ for ordinary restriction to the cell and $\iota^!$ for extraordinary restriction. In the map below, evaluate the degree-$-d$ cohomology sheaves at a point of $C_x$.

<a name="prop:local-primary-form"></a>

**Lemma 4F.1.** The costalk-to-stalk map

$$
H^{-d}(\iota^!E)\longrightarrow H^{-d}(\iota^*E)
$$

has one nonzero Smith invariant, generating $\lambda\mathcal O$. For every $k\ge1$, the invariant $p^k$ occurs in flag size $O(k\log p)$ with at most three rows in each RSK shape.

<a name="proof-prop:local-primary-form"></a>

*Proof.*

If $\operatorname{End}^0(A)=\mathcal O$, denote by $I(A,B)$ the ideal generated by degree-zero composites $A\to B\to A$. For one flower we can see the generator of $I(R,W)$. On the left are three horizontal slices of the foam. Read from the bottom up, first $i$ and then $h$.

[Drawing in the TeX source](../../paper/main.tex#L2418)

Each way round the red ring leaves six strips, one for each arc of $R$. Thus, up to the common sign, we get $2\,\operatorname{id}_R$. Since $i$ and $h$ generate the two mixed Hom groups in degree zero, every such composite is a multiple of this one. We follow this ideal from the web to the cell.

*The web.* The lifted modular decomposition of $U$ has a unique summand $M$ containing a generic copy of $R$. All other composites vanish over $K$, hence over $\mathcal O$. Thus $I(R,M)=I(R,U)=\lambda\mathcal O$.

*The two partial flags.* Write $P_x,P_w$ for the corresponding integral Dynkin projectives. The cyclotomic quotient takes these to $R,M$ up to a common shift. Indeed, over the residue field the quotient gives the projective cover of the same surviving simple, by adjunction and the surjection on idempotent endomorphism rings. Projective lifts are unique ([Wil14](../paper.md#ref-Wil14), §2.3). The two shifts agree because the web copy of $R$ is unshifted and the generic Dynkin multiplicity polynomial is $1$. In either direction, lift the homogeneous matrix entries of a map between $R$ and $M$ in their required degrees, then multiply by the two degree-zero idempotents.

The contravariant Dynkin equivalence ([Wil14](../paper.md#ref-Wil14), (3.1)), restriction to the injective-arrow locus $\mathcal U$ and frame-bundle descent give two-flag objects $A,B$ from $P_x,P_w$. Write $Q$ for the cyclotomic quotient with the common grading shift removed, so $Q(P_x)=R$ and $Q(P_w)=M$. Write $F$ for the contravariant functor to the two flags, using descent inverse to $q^*[d_q]$ for the frame bundle $q$ of relative dimension $d_q$. Thus $F(P_x)=A$ and $F(P_w)=B$ in the dense-orbit normalization. We need to lift a pair of maps in opposite directions to the projectives $P_x,P_w$.

[Drawing in the TeX source](../../paper/main.tex#L2522)

On the web side the two idempotents did the job. On the flag side we use parity, keeping in mind that $F$ reverses the maps. Work equivariantly over $\mathcal O$ with the constant pariversity. Write $E_1,E_2$ for the Dynkin parity complexes corresponding to $P_x,P_w$. The unshifted generic copy at $x$ shows that they are both even or both odd. For the inclusion $t$ of the complement of $\mathcal U$, the obstruction group $\operatorname{Hom}(t^*E_1,t^!E_2[1])$ vanishes ([J+14](../paper.md#ref-JMW14), Corollary 2.8 and Proposition 2.11). Thus degree-zero maps between the restrictions lift. Interchanging $E_1$ and $E_2$ gives the other direction.

The support of $A$ pulls back to the smooth orbit closure for the parabolic longest element $x$ in the double full flag. Smoothness descends along the flag bundle, so $A$ is the shifted constant sheaf on its support. In particular $\operatorname{End}^0(A)=\mathcal O$ and $\operatorname{End}^{<0}(A)=0$. Let $S$ be the multiplicity-one top summand of $P_x\otimes K$, corresponding to the intersection complex of the Dynkin orbit closure labeled by $x$. It maps to $R_K$ under the quotient by [Lemma 4C.2](#lem:dynkin), and to $A_K$ under restriction and descent. Since $R_K$ and $A_K$ are indecomposable, the other summands map to zero on each side. For $u:P_x\to P_w$ and $v:P_w\to P_x$ of degree zero, the middle vertical arrow takes the $S,S$ matrix entry over $K$. It is $c\,\operatorname{id}_S$ since $\operatorname{End}^0(S)=K$. The outer vertical arrows extend scalars.

$$
\begin{array}{ccccc} \operatorname{Hom}^0(R,M)&\twoheadleftarrow&\operatorname{Hom}^0(P_x,P_w)&\twoheadrightarrow&\operatorname{Hom}^0(B,A)\\ \operatorname{Hom}^0(M,R)&\twoheadleftarrow&\operatorname{Hom}^0(P_w,P_x)&\twoheadrightarrow&\operatorname{Hom}^0(A,B)\\[3pt] Q(v)Q(u)&\longleftarrow&vu&\longrightarrow&F(u)F(v)\\ \big\downarrow &&\big\downarrow &&\big\downarrow\\ c\,\operatorname{id}_{R_K}&\longleftarrow&c\,\operatorname{id}_S&\longrightarrow&c\,\operatorname{id}_{A_K}. \end{array}
$$

Both integral composites therefore have the same scalar in $\mathcal O\subset K$. Lifting a pair of maps from either side gives both inclusions, so $I(A,B)=I(R,M)=\lambda\mathcal O$.

*The full flag.* For either refinement $f$, the flag-bundle formula and adjunction express maps between the pullbacks as sums $\sum_h c_h f^*u_h$. Here the tautological classes act naturally, $c_0=1$ and the other $c_h$ have positive degree. A degree-zero map has $\deg u_h=-\deg c_h$. In a composite any term with $\deg c_h+\deg c_j>0$ vanishes by $\operatorname{End}^{<0}(A)=0$. Both refinements therefore preserve the ideal. Fixing the first full flag gives $I(\mathcal E_x(\mathcal O),\mathcal E_w(\mathcal O)) =\lambda\mathcal O$. Restriction to $Y$ surjects on mixed maps by the same parity argument. The lower object there is $\iota_*\mathcal O[d]$, still with scalar degree-zero endomorphisms.

*The cell.* By adjunction a scalar composite factors through $\iota^!E\to \iota^*E$ ([J+14](../paper.md#ref-JMW14), §3.1 and Remark 3.12). Both complexes split into shifted constants on $C_x$. Pick a summand $\mathcal O[d+t]$ of $\iota^!E$ and a summand $\mathcal O[d+s]$ of $\iota^*E$. Going from $\mathcal O[d]$ through these two summands and back to $\mathcal O[d]$ gives three degrees $t,s-t,-s$ in stabilizer cohomology. For a nonzero term all three must be nonnegative. They add up to zero, so $s=t=0$. We are left with a column, the matrix in the lemma and a row. Taking the column and row to be coordinate vectors picks out any one entry. Thus the matrix in the lemma has entry ideal $\lambda\mathcal O$. Over $K$ the unshifted intersection complex of $X_x$ contributes an identity block of rank one. Any other nonzero middle block would split off another copy on $Y$ by adjunction, contrary to the generic decomposition. Parity makes both modules free, so the entry ideal gives its sole nonzero Smith invariant. Taking $n=p^k$ in [Theorem 1B.1](../paper.md#thm:integer-pairings) gives $\lambda=p^k$. Using the aligned labels gives the size and row bounds. □

So far we have used the indecomposable parity extension at $w$. A reduced word for $w$ gives a Bott–Samelson object. The word can change the other summands, but our summand occurs once for every choice.

<a name="cor:integral-local-intersection"></a>

**Lemma 4F.2.** For the aligned binary labels $x<w$ of [Theorem 1C.1](../paper.md#thm:flags), the integral middle local intersection form at $C_x$ has a direct summand $\mathbb Z/n\mathbb Z$ in its cokernel for every reduced expression of $w$.

<a name="proof-cor:integral-local-intersection"></a>

*Proof.*

For $p\mid n$ the shifted Bott–Samelson pushforward over $\mathbb Z_p$ is parity. The resolution is an isomorphism over $C_w$, so its restriction there is $\mathbb Z_p[\ell(w)]$. This gives exactly one unshifted copy of $\mathcal E_w(\mathbb Z_p)$ ([J+14](../paper.md#ref-JMW14), Theorem 4.6 and Proposition 4.11). The local form respects the splitting, so its cokernel has a summand of order $p^{v_p(n)}$ by [Lemma 4F.1](#prop:local-primary-form). The labels and reduced word are fixed as $p$ varies. Flat extension of the integral local cochains gives the same matrix over $\mathbb Z_p$. The resulting cyclic summands in the primary parts of the integral cokernel together give $\mathbb Z/n\mathbb Z$. □

<a name="statement-4F.3"></a>

**Remark 4F.3.** For $j:Y\setminus C_x\hookrightarrow Y$, the same invariant gives the torsion subgroup $\mathcal O/\lambda\mathcal O$ of $H^{-d}(\iota^*Rj_*j^*E)$. This follows from the triangle with $\iota^!E$ and $\iota^*E$, since $H^{-d+1}(\iota^!E)=0$. Here the coefficient complex on the punctured neighborhood is the parity extension. The cyclic summand $\mathbb Z/n\mathbb Z$ in [Lemma 4F.2](#cor:integral-local-intersection) belongs to the Bott–Samelson cokernel. For the ordinary integral intersection complex on $X_w$, [Theorem 1C.1](../paper.md#thm:flags) detects $p$-torsion in a stalk or costalk for each $p\mid n$. Its torsion exponents remain open.

<a name="sub:layered"></a> <a name="section-4G"></a>

### 4G. One Schubert variety for many primes

In $S_{3k}$, let $b_k$ list the increasing triples $(3k-2,3k-1,3k),\ldots,(1,2,3)$ in decreasing block order. Put $Y_k=X_{b_k}$. The first panel in [Figure 27](#fig:layered) shows $b_5$. The construction below fits both examples in $Y_5$ using aligned cuts. Keeping its first six entries leaves room for the one-flower stratum in $S_9$. Keeping its first two leaves room for the two-flower stratum in $S_{13}$, using cut $b$ in [Figure 26](#fig:flag-two-cuts). Their multiplicities in the reduction of the same integral intersection complex detect $2$ and $3$, respectively.

<a name="fig:layered"></a>

**Figure 27.** Two strata in $Y_5$. The shaded prefix agrees with $b_5$. The web prescribes the relative order of the remaining dots. In each panel, column $i$ records the value in position $i$, counted from below. [Drawing](../../Hexagonal_webs.pdf#page=30)

Write $\mathrm{IC}_A(u)$ for the perverse middle intersection complex of $X_u$ over $A$. Write $[M:L]$ for the multiplicity of a simple object $L$ in a perverse sheaf $M$ and $\otimes^{\mathbf L}$ for derived tensor product.

<a name="thm:layered"></a>

**Lemma 4G.1.** For $k\ge8$ and $2\le n\le 2^{\lfloor k/4\rfloor}+1$ there is an explicit $z_{n,k}<b_k$ such that, for every prime $p$,

$$
[\mathbb F_p\otimes_{\mathbb Z}^{\mathbf L}\mathrm{IC}_{\mathbb Z}(b_k): \mathrm{IC}_{\mathbb F_p}(z_{n,k})]=\mathbf{1}_{p\mid n}.
$$

<a name="proof-thm:layered"></a>

*Proof.*

Write $d(t)=t^{-1}w_0$, where $w_0$ is the longest permutation in the symmetric group containing $t$. Evaluation at $1$ forgets the grading shifts. Achar and Riche's decomposition formula gives

$$
[\mathbb F_p\otimes_{\mathbb Z}^{\mathbf L}\mathrm{IC}_{\mathbb Z}(d(u)): \mathrm{IC}_{\mathbb F_p}(d(v))] = \bigl([\underline H_u]\,{}^p\underline H_v\bigr)(1).
$$

Indeed, their parity entry $(a,b)$ sums shifts for $a^{-1},b^{-1}$ and equals the projective entry $(aw_0,bw_0)$. The projective matrix is the transpose of the intersection-complex matrix ([AR16](../paper.md#ref-AR16), §2.7 and Theorem 2.6). All primes are good for $\mathrm{GL}_D$ and flat extension to $\mathbb Z_p$ commutes with middle extension.

Take the aligned binary pair $x<w$ in $S_D$ from [Theorem 1C.1](../paper.md#thm:flags), with $2r$ signed legs and $D=\lfloor3r/2\rfloor$. The formula and [Lemma 4D.2](#cor:chain-flag-coefficient) give the required multiplicity in $X_{d(x)}$. Since $d$ reverses Bruhat order, the matching now tells us which Schubert variety to take. The web tells us where to look inside it.

For cut $b$ in [Figure 26](#fig:flag-two-cuts), turn each dot picture a quarter turn counterclockwise.

[Drawing in the TeX source](../../paper/main.tex#L2713)

The last column becomes the top row. In general, the dot $(i,t(i))$ moves to $(D+1-t(i),i)$. For instance, $w(13)=10$ gives $d(w)(4)=13$. It remains to find room for $D$ letters.

For $n\ge4$, if $j$ is the bit length of $n-2$, then $2r\le16j-2$ and $j\le\lfloor k/4\rfloor$. Hence $D\le12j-2\le3k$. For $n=2,3$ our chosen cuts give $D=9,13$, respectively, so these two examples fit already at $k=5$.

It remains to fit this pair in $Y_k$. The last $D$ entries of $b_k$ have relative order $d(x)=xw_0$, since the aligned lower label $x$ is an involution. This relative order consists of an increasing block of size $D\bmod3$ followed by increasing triples in descending block order. Keep the first $3k-D$ entries of $b_k$ and put its remaining values in relative order $d(w)$. This is $z_{n,k}$. For instance, in the last panel of [Figure 27](#fig:layered) we keep $13,14$. The unused values are $1,\ldots,12,15$, so the red dot of $d(w)$ ends up in column $6$ at height $15$.

Project to the partial flag of the first $3k-D$ steps. The common prefix determines a cell $C$ open in the image of $Y_k$. Unipotent echelon representatives transport the fiber over the coordinate flag to each point of $C$. At that flag the unused coordinate indices identify the dense fiber cell with $C_{d(x)}$. Taking its closure in the fiber gives the stratified product $C\times X_{d(x)}$ over $C$. The cell of $z_{n,k}$ corresponds to $C\times C_{d(w)}$. Thus the restriction of $\mathrm{IC}_{\mathbb Z}(b_k)$ is the pullback from $X_{d(x)}$, shifted by $\dim C$. Exact restriction preserves the multiplicities of the surviving simple strata. □

<a name="cor:many-constituents"></a>

**Lemma 4G.2.** Let $k\ge8$ and $M=2^{\lfloor k/4\rfloor}+1$. For each prime $p\le M$, the reduction of $\mathrm{IC}_{\mathbb Z}(b_k)$ has at least $\lfloor M/p\rfloor/10$ distinct multiplicity-one constituents. The characteristic cycle of the ordinary complex intersection cohomology $D$-module of $Y_k$ has at least $c\,2^{k/4}$ distinct irreducible components, for an absolute $c>0$.

<a name="proof-cor:many-constituents"></a>

*Proof.*

Integers with distinct sets of prime divisors give distinct strata by [Lemma 4G.1](#thm:layered). Just reduce at a prime dividing exactly one of them. Take $n=pt$, with $t\le L=\lfloor M/p\rfloor$ squarefree and prime to $p$. Discard multiples of $p$ and of prime squares $q^2$ for $q\ne p$. There remain at least

$$
L\big(1-\tfrac1p-\sum_{q\ne p}q^{-2}\big)  \ge L\big(\tfrac34-\sum_{j=2}^{\infty}j^{-2}\big)>L/10
$$

choices, since $(p-1)/p^2\le1/4$. Their prime divisor sets are distinct. For $p=2$, the corresponding conormal closures occur in the characteristic cycle with at least the modular decomposition multiplicity ([VW13](../paper.md#ref-VW13), Theorem 2.1). □

<a name="statement-4G.3"></a>

**Remark 4G.3.** The $t$-fold Kashiwara–Saito product also has at least $2^t$ conormal components ([KS97](../paper.md#ref-KS97), [VW13](../paper.md#ref-VW13)). Here the stratum in $Y_k$ records all prime divisors of $n$. The choice of triples matters: if a permutation $u$ has no increasing subsequence of length three, $x=w_0u^{-1}$ avoids $321$. By [Remark 4D.3](#rem:three-row-threshold) and the decomposition formula,

$$
[\mathbb F_p\otimes_{\mathbb Z}^{\mathbf L}\mathrm{IC}_{\mathbb Z}(u):\mathrm{IC}_{\mathbb F_p}(z)] =\delta_{u,z}.
$$

In particular reversing the order of increasing pairs gives simple reduction at every prime.

<a name="sub:lusztig-james"></a> <a name="section-4H"></a>

### 4H. Lusztig's and James's conjectures

The web gives a specified coefficient for a pair of permutations whose RSK shapes have at most three rows. For the comparison with Williamson we can forget the permutations and just keep the integer. For James we will use both permutations to write down a particular adjustment matrix entry.

Take an ordinary chain of $n$ flowers, with $r=3(n+1)$ matched boundary pairs. For $n\ge3$, write the end vectors in [(3B.1)](../paper.md#eq:transfer) as rows or columns of the squares of the top and bottom transfer matrices. The count is then a matrix entry of a word of length $n+1$ in those two matrices. For $n=1,2$ take the upper-right entry of the square or cube of the top matrix, respectively. Williamson realizes these entries up to sign as rank-one Bott–Samelson forms in flag size $3n+8$ ([Wil17](../paper.md#ref-Wil17), §6.2). Together with congruence expansion this gives a Bott–Samelson cokernel with a summand $\mathbb Z/n_0\mathbb Z$ in flag size $O(\log n_0)$ for every $n_0\ge2$. Indeed, the scalar $\lambda$ in [Lemma 3F.3](../paper.md#cor:log-prime) satisfies $v_p(\lambda)=v_p(n_0)$ at each $p\mid n_0$, so $\mathbb Z/n_0\mathbb Z$ splits off $\mathbb Z/\lambda\mathbb Z$. For $n_0=p$ prime, ([BT26](../paper.md#ref-BT26)) gives $p$-torsion in flag size $O(\log p)$.

<a name="statement-4H.1"></a>

**Example 4H.1.** For the Fibonacci prime $F_{47}=2\,971\,215\,073$, the $45$ flowers give flag size $207$. Williamson's size is $143$. For the equioriented comparison, forking gives $414$ positive legs. The dimension-vector entries $3\min(i,138)-i$ for $1\le i<414$ sum to flag size $57\,132$ ([LM98](../paper.md#ref-LM98)). Two smaller aligned cuts illustrate the binary construction:

$$
\begin{array}{c|c|cc|c|c} \text{absolute pairing }\lambda&D&\ell(x)&\ell(w)&\text{RSK shape of }w& \text{primes with }[\underline H_x]\,{}^p\underline H_w=1\\ \hline 6&25&24&82&(12,8,5)&2,3\\ 13&42&42&172&(18,14,10)&13 \end{array}
$$

For $6$, the doubled rail in [Figure 4](../paper.md#fig:intro-six) changes $(2,1)$ to $(4,1)$ and closing gives $4+2=6$. From the marked cut the first two legs have weights $1,2$. The depths go $0,1,0$ in the matching and $0,1,2$ in the web. The rule of [Example 4A.1](#ex:flag-braden) puts $1$ in column one of both tableaux and $2$ in columns two and three for the matching, one and two for the web. Reading the remaining legs the same way and applying [Lemma 4B.1](#lem:rectangle-two-rsk) gives the two permutations in [Example 1C.4](../paper.md#ex:intro-six). To check the order of the flags, the intervals $[1,32]$ and $[2,33]$ have multiplicities $1$ and $0$ in this web. These are entries $(1,2)$ and $(2,1)$ of the relative-position matrix, with left flag increments indexing its rows. The second row of the table uses the $56$ legs of [Figure 22](../paper.md#fig:binary). Both cuts are specified in `binary_flags.py`.

<a name="proof-cor:james"></a>

*Proof of [Theorem 1D.1](../paper.md#cor:james).*

Since ${}^p\underline H_w\ne\underline H_w$, Williamson's criterion gives the failure of Lusztig's conjectured bound for $p>D$ ([Wil17](../paper.md#ref-Wil17), Proposition 7.2). For James assume $p>D(D-1)/2$ and put

$$
\rho_D=(D-1,\ldots,0),\qquad \sigma=(p-1)\rho_D,\qquad \eta_t=(\sigma+t w_0\rho_D)' \quad(t\in S_D),
$$

where $w_0$ is the longest permutation in $S_D$ and the prime conjugates the partition. The partitions $\eta_t$ index the decomposition entries below. Write $h_{x,w}(v)$ and ${}^ph_{x,w}(v)$ for the coefficients of the standard basis element $H_x$ in $\underline H_w$ and ${}^p\underline H_w$, respectively. In the $p$-restricted convention, Ringel duality and the Schur functor identify the decomposition numbers with costandard row $\eta_s$ and simple column $\eta_t$ as $(\mathcal D_0)_{\eta_s,\eta_t}=h_{s,t}(1)$ and $(\mathcal D_p)_{\eta_s,\eta_t}={}^ph_{s,t}(1)$ for $s,t\in S_D$ ([Wil17](../paper.md#ref-Wil17), §8). The extra summand at $x$ contributes $h_{x,x}(1)=1$ and the remaining contributions are nonnegative. This already detects a change of decomposition number. But taking the coefficient of $H_x$ can pick up other summands as well. The adjustment matrix isolates the contribution of $\underline H_x$.

The beta numbers (abacus bead positions) $p(D-i)+t^{-1}(i)-1$ for $\eta_t'$ slide to $0,\ldots,D-1$. Thus the partitions have empty $p$-core and block weight $D(D-1)/2$. For $t\in S_D$, the $p$-quotient of $\eta_t$ has a column $(1^{D-t(j)})$ on runner $D-j$ for $1\le j\le D$ and is empty elsewhere (runners numbered from zero, with a multiple of $p$ beads). Passing from $D$ to $p$ beads moves runner $j-1$ to $p-D+j-1$, which conjugation sends to $D-j$.

To illustrate the runner numbering, take Braden's $w=46718235$ and $p=29$. We show only runners $0$ to $7$. Slide each bead up to get the core. The number of steps gives the height of the corresponding column on the right.

[Drawing in the TeX source](../../paper/main.tex#L2902)

Follow $w(6)=2$ again. The bead on runner $5$ sits $8-2=6$ steps down, at position $6\cdot29+5$. Passing to $29$ beads moves it to runner $5+(29-8)=26$. Conjugation puts the column of six boxes on runner $28-26=2$.

Why can we restrict the product $\mathcal D_p=\mathcal D_0 A$, with adjustment matrix $A$, to our list? By triangularity, only partitions between the two labels in dominance order can intervene. These labels form a dominance interval in the block. Indeed, the conjugate of an intervening partition has at most $D$ parts, and its $D$ beta numbers $b_1>\cdots>b_D$ have residues $0,\ldots,D-1$ in some order. Since the residues sum to $D(D-1)/2<p$, dominance bounds on each partial sum give $\sum_{i=1}^k\lfloor b_i/p\rfloor=\sum_{i=1}^k(D-i)$. Taking differences gives $\lfloor b_i/p\rfloor=D-i$, as required. We can therefore compare the two products on this list. Expand first in the ordinary KL basis and then take the coefficient of $H_s$ at $v=1$.

$$
{}^ph_{s,t}(1)=\sum_{u\in S_D} h_{s,u}(1) \bigl([\underline H_u]\,{}^p\underline H_t\bigr)(1).
$$

The first factor is the $(\eta_s,\eta_u)$ entry of $\mathcal D_0$. Comparing with $\mathcal D_p=\mathcal D_0 A$ gives the second factor as the $(\eta_u,\eta_t)$ entry of $A$. In particular,

$$
A_{\eta_x,\eta_w}=\bigl.([\underline H_x]\,{}^p\underline H_w)\bigr|_{v=1}=1.
$$

For $n=p$ with $p-2$ of bit length $j$, we have $D\le12j-2$. At $j=15$ already $2^{14}>\binom{178}{2}$. Each successive doubling of $2^{j-1}$ exceeds the growth factor of $\binom{12j-2}{2}$. The case $j=14$ also gives the inequality for $p\ge2^{14}$, completing the proof of [Theorem 1D.1](../paper.md#cor:james). □

<a name="statement-4H.2"></a>

**Example 4H.2.** The $45$-flower prime satisfies $\binom{207}{2}=21\,321<F_{47}$. For a smaller James example take $17$ flowers with marks `TBTBTBTTBTTBTBTB`. Here `T` marks the upper shared face and `B` the lower one. The row before the final bottom rung is $(773,1263)$, giving the prime $3299$. Now $D=81$ and $\binom{81}{2}=3240<3299$. Here $x,w\in S_{81}$, while $\eta_x,\eta_w$ are partitions of $10\,688\,760$. At the first aligned cut $(\ell(x),\ell(w))=(81,283)$ and $\operatorname{sh}(w)=(45,26,10)$. For instance, $x$ starts with $3,2,1$. So in the $3299$-quotient of $\eta_x$ the runners $80,79,78$ carry columns of heights $78,79,80$, respectively. The program `james_partitions.py` prints the two partitions as distinct parts with multiplicities.

<a name="statement-4H.3"></a>

**Example 4H.3.** Speyer's characteristic-$7$ counterexample to James's conjecture for the Hecke algebra of $S_{24}$ at a primitive fourth root of unity comes from a Specht module Gram matrix ([Spe26](../paper.md#ref-Spe26), Theorem 1.1 and §3). This example lies outside our James family, which has quantum characteristic $p$.

After deleting its six zero rows and columns, Speyer's Gram matrix is integrally congruent to the negative Cartan matrix of type $A_{13}$. Take the fourteen fitting orientations of the all-top chain of thirteen flowers as an orthonormal basis. Their sum has squared norm $14$, the absolute value of the foam pairing, and its orthogonal complement is the $A_{13}$ root lattice. See [Figure 28](#fig:speyer-flower-lattice).

When the quantum characteristic equals $p$, the smallest examples known to Mathas are two for $S_{44}$ in characteristic seven, both of block weight six ([Matxx](../paper.md#ref-Matxx)). These don't seem to arise from our construction.

<a name="fig:speyer-flower-lattice"></a>

**Figure 28.** The contracted red graph of the all-top chain of thirteen flowers. The downward route $i$ determines a directed cycle, shown in blue for $i=6$. Leaving the arrows as drawn or reversing one cycle gives the fourteen fitting orientations. [Drawing](../../Hexagonal_webs.pdf#page=34)

<a name="sec:better"></a> <a name="section-4I"></a>

### 4I. Optimal torsion explosion and some proliferation via flowers

So far we have grown flowers along a chain. We can also branch, or add whole layers of hexagons and fill a patch of the plane. [Figure 29](#fig:where-flowers-grow) shows what this buys us. A strip can be made entirely of hexagons and have no complete flowers. A honeycomb disk of radius $L$ has $1+3L(L+1)$ bounded faces and $6(L+1)$ boundary legs. Spacing the centers a fixed distance apart gives $\Theta(L^2)$ disjoint flowers.

<a name="fig:where-flowers-grow"></a>

**Figure 29.** Each cell depicts a bounded face. The strip has no complete flower. The patch has three disjoint flowers, outlined in red. [Drawing](../../Hexagonal_webs.pdf#page=34)

The same geometry occurs more generally. For a connected non-elliptic web with $b$ legs, Euler's formula and trivalence give

$$
d_\infty+\sum_{f\text{ bounded}}\big(d(f)-6\big)=4b-6,
$$

as in [Lemma 3F.4](../paper.md#prop:size). Here $d(f)$ is the number of sides of $f$ and $d_\infty$ is the length of the outer face walk. Each nonhexagon has at least eight sides, so their total perimeter and $d_\infty$ are both $O(b)$. Thus only $O(b)$ faces are nonhexagons or touch a nonhexagon or the boundary. With $\Theta(b^2)$ bounded faces, the remaining faces contain $\Theta(b^2)$ disjoint flowers.

The first gain is in the size of the pairing for a given boundary. In [Figure 30](#fig:torsion-explosion-optimization), both arrangements have seven cells and give webs with $48$ legs. The chain reaches $34$ and the branched patch gives $41$ by [Lemma 3G.2](../paper.md#lem:polygon-closure).

<a name="fig:torsion-explosion-optimization"></a>

**Figure 30.** Two marked dissections with the same boundary cost. On the right, the two states of the shaded middle cell give $25$ and $16$ fitting orientations. Filled vertices need two outgoing arrows, open vertices one. [Drawing](../../Hexagonal_webs.pdf#page=35)

How far can the boundary savings go? Williamson attains primes exponential in the flag size ([Wil17](../paper.md#ref-Wil17), §6.2 and Appendix A). An odd prime dividing an exact red graph scalar is at most $2^{b-2}$ by [Lemma 3F.4](../paper.md#prop:size). This leaves room to improve the constant within the scalar construction. The disk suggests a different scale: its disjoint flowers already give a foam composite of size $2^{\Theta(L^2)}$, entirely from factors of two. The catch is that we have computed one composite. As in [Section 4F](#sub:local-form), we need to know what happens to the rank of the full pairing modulo $p$. Could overlapping reductions through the same lower label give a nonzero Smith invariant of the full integral pairing with a prime divisor $p\ge\exp(cL^2)$ for some $c>0$ and arbitrarily large $L$? If such a rank drop transferred to flags of size $O(L)$, it would give flag size $O(\sqrt{\log p})$ along those primes, improving the order attained by Williamson's examples. Such examples would give, along the same primes, counterexamples to Lusztig's bound for $\operatorname{SL}_D$ with $D=O(\sqrt{\log p})$ and to James's conjecture in $S_{k}$ on $k=O(p\log p)$ letters, by the argument in [Section 4H](#sub:lusztig-james).

<a name="L:Optimal"></a>

**Lemma 4I.1.** The square-root-log scale would be optimal in order for almost all primes.

<a name="proof-L:Optimal"></a>

*Proof sketch.*

One reduced word per permutation in $S_d$ gives at most $(d!)^2$ pairs of labels, each with at most $d(d-1)+1$ grading blocks since the defect is bounded in absolute value by the word length. Their ranks in all shifts detect the torsion primes ([JW17](../paper.md#ref-JW17), §3, Lemma 3.4). Their dimensions are at most $2^{d(d-1)/2}$. In the localized subexpression basis for a reduced word for the lower label $x$, only the all-ones subexpression gives $x$. Maps through lower labels vanish on this summand and the identity acts by one, so the diagonal entry of a degree-zero leaf composite there is its integral local-form entry. At the specialization $X_i=i$ of the nil Hecke polynomial coordinates, all roots have absolute value between $1$ and $d-1$. Each localized generator acts on at most three strands and its fixed local matrix has only roots in the denominators, so its matrix has row sums of absolute values bounded by $d^{O(1)}$. A light leaf uses $O(d^2)$ steps, for each of which we may choose $O(d^4)$ braid moves by ([AD10](../paper.md#ref-AD10)). For two leaves of opposite degrees, multiplying the row norms bounds this entry by $d^{O(d^6)}$. Every rank-dropping prime divides a chosen nonzero minor of maximal rank. One such minor per block suffices. If its determinant is $m$, at most $\log_2|m|$ primes can lower the rank of that block. Hadamard's inequality and summing over $d\le D$ give at most $2^{D(D-1)/2+O(D\log D)}$ torsion primes through flag size $D$. For $D=\lfloor c\sqrt{\log X}\rfloor$ with $c>0$ small, this is $o(X/\log X)$. Hence for a density-one set of primes $p$, Schubert $p$-torsion requires flag size at least $c\sqrt{\log p}$. □

One can already do this count for full degree-zero foam pairings with a matching. For each signed boundary on $b$ legs there are at most $3^b$ non-elliptic webs ([Kup96](../paper.md#ref-Kup96)). Their mixed closures with matchings have $O(b^2)$ edges, as in the proof of [Lemma 5B.1](../paper.md#cor:optimal-web). Circle, digon and square removal give at most $2^{O(b^2)}$ basis foams, each built in $O(b^2)$ steps. To read off an entry up to sign, close the composite with two dots on each matching circle. Cutting the $O(b^2)$ necks leaves at most $2^{O(b^2)}$ terms, each $0$ or $\pm1$ by the sphere and theta relations. The same minor count now gives at most $2^{O(b^2)}$ rank-dropping primes through $b$ legs, hence the same square-root lower bound for almost all primes.

In another direction, for a fixed prime $p$, ([BT26](../paper.md#ref-BT26)) show that the proportion of Schubert varieties carrying $p$-torsion tends to one. That paper starts with a torsion example in flag size $m=O(\log p)$. In type $A$, the block argument therein bounds the exceptional proportion in $S_D$ by $(1-1/m!)^{\lfloor D/m\rfloor}$. A smaller planar example would improve that estimate. So would finding $s$ distinct upper labels carrying $p$-torsion at the same size $m$, since each block would then have $s$ chances to match and $1/m!$ would become $s/m!$.

Packing a disk suggests looking within one Schubert variety as well. Can these flowers give $2^{cL^2}$ cyclic $2$-primary summands in one degree of an integral intersection cohomology stalk or costalk at flag size $O(L)$? The next step is to see which contributions survive in the full integral pairings and then in intersection cohomology. We leave the planar questions open.
