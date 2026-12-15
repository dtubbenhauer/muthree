[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=35)

<a name="sec:honeycomb"></a> <a name="section-5"></a>

## 5. From flowers to large change-of-basis coefficients

What happens if we leave the flowers in the honeycomb? Reducing $k$ disjoint flowers and composing with the reflection gives one scalar $\pm2^k$. Here we want $2^k$ summands of the same web. In each disk we can take the matching or its complement. Can some of these choices give zero when we glue the disks back in? The remaining sections are close to ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)).

<a name="section-5A"></a>

### 5A. One projector for each subset

Index the hexagons by axial coordinates $(u_1,u_2)$. The honeycomb disk $H_L$ consists of those with $\max(|u_1|,|u_2|,|u_1+u_2|)\le L$. Attach a leg at each bivalent perimeter vertex and orient the web bipartitely. Cf. [Figure 31](#fig:packing).

<a name="fig:packing"></a>

**Figure 31.** Seven disjoint flowers. Reducing the seven dashed rings gives scalar $\pm 2^7$. Keeping the individual rings gives $2^7$ orthogonal projectors. [Drawing](../../Hexagonal_webs.pdf#page=36)

Each new layer adds six legs, so $H_L$ has $b=6(L+1)$ legs and $O(L^2)$ vertices. Take the flowers centered in $4\mathbb Z^2$ with $\max(|u_1|,|u_2|,|u_1+u_2|)\le L-2$. Their disks are disjoint and their number is $k=\Theta(L^2)$.

In disk $j$ let $h_j$ be the reduction to the six arcs $R$ and $i_j$ its reflection, as in [Figure 1](../paper.md#fig:flower). Keeping $i_j$ fixed, choose the sign of $h_j$ so that $h_j i_j=2\,\operatorname{id}_R$. Then $E_j=i_jh_j/2$ projects onto the matching. Extend it by the identity outside the disk.

Look at one disk and drop the index. Read from the bottom up.

[Drawing in the TeX source](../../paper/main.tex#L3164)

On the left we start with the matching. In the middle we start with the flower. Stack two copies of the middle picture and the shaded part is exactly the picture on the left. This is why we divide by two. The disks are disjoint, so the $E_j$ commute. For $I\subseteq\{1,\ldots,k\}$ put

$$
Q_I=\prod_{j\in I}E_j\prod_{j\notin I}(1-E_j).
$$

These projectors are orthogonal and sum to one. We need all of them to survive. For instance, on the two numbered disks in [Figure 31](#fig:packing), $E_1(1-E_2)$ asks for the matching in disk $1$ and its complement in disk $2$.

<a name="lem:packing-projectors"></a>

**Lemma 5A.1.** Every $Q_I$ is nonzero over $\mathbb C$.

<a name="proof-lem:packing-projectors"></a>

*Proof.*

Deform the dot relation to $X^3=c$ over $\mathbb C[c]$, with $\deg c=6$ and $X$ denoting the dot operator. Circle, digon and square decompositions give finite graded-free Hom spaces ([MV07](../paper.md#ref-MV07), Lemma 2.9). For six disjoint arcs, the circle decomposition puts the identity in degree zero and all other basis elements in positive degrees. Since $c$ has positive degree, the relation $h_ji_j=\pm2\,\operatorname{id}$ at $c=0$ holds throughout the deformation. Indeed, a correction divisible by $c$ would need an endomorphism of the six arcs in degree at most $-6$. So we can use the same projectors at $c=1$, where we can count colorings.

At $c=1$ the three roots of $X^3=1$ give three edge colors. For fixed boundary colors the matrix algebra of endomorphisms has a basis of matrix units indexed by pairs of compatible web colorings ([M+14](../paper.md#ref-MPT14), Theorem 3.10 and Proposition 3.13). Give the full honeycomb its periodic three-coloring of faces, with adjacent faces colored differently. Give each edge the missing color, including the edges cut by the outer boundary. Fix this coloring outside the flower disks. The projector onto colorings with this exterior commutes with the $E_j$ because their foams are vertical there. It suffices to see a nonzero matrix for this one exterior. In particular, we can keep the colors on the twelve ends of each disk fixed.

Write $d_j$ for the number of extensions across disk $j$. The switch in [Figure 32](#fig:colorings) gives $d_j\ge2$ (the pictured boundary has $21$ extensions).

<a name="fig:colorings"></a>

**Figure 32.** The two colors around the central hexagon can be interchanged with the exterior fixed. Each arc in the reduction joins two ends of the same color. [Drawing](../../Hexagonal_webs.pdf#page=37)

On every disk, up to cyclic rotation and permuting the colors, the twelve ends read $(\alpha,\alpha,\beta,\beta)^3$. The matching joins successive pairs, so its six arcs have the unique coloring $(\alpha,\beta)^3$.

Where do the $21$ come from? Each petal has three edges on the rim. The first and last have the same color since the two legs agree. Put a dot in the petal if this color is blue. Two dotted petals cannot be neighbors. The dots determine the rim and hence the spokes.

[Drawing in the TeX source](../../paper/main.tex#L3281)

Each product counts placements of the dots times fillings of the center. For one filling, copy the common color to the edge of the petal on the central hexagon. Changing one central edge forces the same two colors to switch all the way round. This works only in the first and last pictures. For nonvanishing we only need the two colorings in [Figure 32](#fig:colorings).

For a subset $J$ of the disks, let $V_J$ be the complex vector space on colorings of the web reduced at $J$ with our fixed exterior. Each unreduced disk $j$ still has $d_j$ independent choices, so $\dim V_J=\prod_{j\notin J}d_j$. The reduction $h_J$ and its normalized reflection $i_J$ preserve the exterior colors. On these spaces they give

$$
V_\varnothing \xrightarrow{ h_J } V_J \xrightarrow{ i_J } V_\varnothing,\qquad h_Ji_J=\operatorname{id}_{V_J},\qquad i_Jh_J=\prod_{j\in J}E_j .
$$

The first identity follows by canceling the signed factor of two at each reduced disk. Thus the rank of the product is $\dim V_J$ (cf. ([MV07](../paper.md#ref-MV07), §3)). For the two disks in [Figure 31](#fig:packing) fix all other colors. Of the $21^2$ choices, reducing either disk leaves $21$ and reducing both leaves one. Hence $E_1(1-E_2)$ has rank $21-1=20$ and $(1-E_1)(1-E_2)$ has rank $21^2-21-21+1=400$. Inclusion-exclusion gives

$$
\operatorname{rank}(Q_I)=\prod_{j\notin I}(d_j-1)=20^{k-|I|}>0
$$

on the same exterior.

Now return to $c=0$. If $Q_I=cT$, then $Q_I=Q_I^2=c^2T^2$, and we can repeat this. If $Q_I$ vanished at $c=0$, idempotence would put it in $c^r\operatorname{End}(H_L)$ for every $r$. Graded freeness rules this out. In the ordinary fiber the normalized foams lie in the finite free degree-zero endomorphism algebra over $\mathbb Z[1/2]$. This algebra embeds into its scalar extension to every characteristic-zero field, so nonvanishing over $\mathbb C$ gives nonvanishing over each such field. □

<a name="proof-thm:honeycomb"></a>

*Proof of [Theorem 1E.1](../paper.md#thm:honeycomb).*

The $2^k$ nonzero projectors give at least $2^k$ indecomposable summands, counted with multiplicity. How many different shifted types can occur? Two orthogonal projectors may well have isomorphic images. In fact this is what we want. Copies with the same label and the same shift contribute to a single coefficient of a single power of $v$. Up to shift, the indecomposables are indexed by dual canonical vectors ([M+14](../paper.md#ref-MPT14), Theorem 5.31), with at most $3^b$ labels. Write $P_{H_L}$ for the projective of $H_L$. Its grading shift down by $b$, denoted $P_{H_L}\{-b\}$, is self-dual ([M+14](../paper.md#ref-MPT14), Lemma 5.30). Taking self-dual representatives of the indecomposables, a summand at shift $s$ also occurs at shift $-s$. These copies give an endomorphism of degree $2|s|$. Use the identity between the underlying copies, going in the direction of nonnegative degree. The bracket of the double has degree $O(L^2)$ by circle, digon and square reduction. Hence only $O(L^2)$ shifts can occur.

Some shifted indecomposable has multiplicity at least $2^k/(O(L^2)3^b)=2^{\Omega(L^2)}$. Its multiplicity is the coefficient of the corresponding power of $v$ in the web-to-dual-canonical expansion. Forking each negative leg changes $b$ to $9(L+1)$ and adds $O(L)$ vertices. The exterior coloring extends over the forks and all the local projectors still commute, so the same count proves the all-positive case of [Theorem 1E.1](../paper.md#thm:honeycomb). □

<a name="section-5B"></a>

### 5B. The sharp exponent

Let $M(b)$ be the largest coefficient of a single power of $v$ in the dual canonical expansion of a non-elliptic planar web with at most $b$ legs.

<a name="cor:optimal-web"></a>

**Lemma 5B.1.** In characteristic zero, $M(b)=2^{\Theta(b^2)}$, also for all-positive boundaries. All the $Q_I$ remain nonzero in odd characteristic.

<a name="proof-cor:optimal-web"></a>

*Proof.*

For the lower bound take the largest honeycomb within the leg budget. For the upper bound draw the dual diskoid as in [Figure 33](#fig:honeycomb-dual). Each trivalent web vertex gives a triangle. Each internal face gives a vertex of degree at least six by non-ellipticity ([F+13](../paper.md#ref-FKK13), §3.3 of the preprint).

<a name="fig:honeycomb-dual"></a>

**Figure 33.** The seven-hexagon web $H_1$ and its dual diskoid. The shaded triangle joins the centers of the three faces at one web vertex. The central hexagon gives the marked vertex of degree six. Each of the twelve legs meets one boundary edge. [Drawing](../../Hexagonal_webs.pdf#page=38)

Split the diskoid at boundary cut vertices and discard edges in no triangle. The disk pieces have simple boundaries of total perimeter at most $b$. Take two tripods and an arc. The red vertex in the middle picture is dual to the region between the three components.

[Drawing in the TeX source](../../paper/main.tex#L3429)

The boundary walk uses the red edge twice, once for each end of the arc. Splitting at the red vertex and dropping this edge leaves two triangles of total perimeter six. For a piece of perimeter $l$, the number $V$ of vertices is $O(l^2)$ by the isoperimetric inequality of Angel, Benjamini and Horesh ([A+18](../paper.md#ref-ABH16)). Euler's formula gives $2V-l-2=O(l^2)$ triangles. Even counting circles from boundary arcs, the double therefore has $O(b^2)$ edges.

At $v=1$ there are at most three color choices per edge and the local tensor entries have absolute value at most one. By [Lemma 2B.1](../paper.md#lem:mixed-hom), the total endomorphism dimension is at most $3^{O(b^2)}$. Multiplicity $d$ at one shift contributes $d^2$ matrix units in degree zero. We may independently choose which copy to project onto and which copy to include back into the web. This gives the claimed upper bound.

Finally $Q_I$ is defined over $\mathbb Z[1/2]$. If it vanished modulo an odd prime $p$, idempotence would put it in every $p^r\operatorname{End}(H_L)$, contradicting freeness and [Lemma 5A.1](#lem:packing-projectors). □
