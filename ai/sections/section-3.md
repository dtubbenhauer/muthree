[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=13)

<a name="sec:chains"></a> <a name="section-3"></a>

## 3. Overlapping flowers

This section is the technical heart of the paper.

<a name="section-3A"></a>

### 3A. One octagon at each join

Start with two flowers whose red rings share one edge $AB$. The red vertices $A$ and $B$ stand for the two shared hexagons. On the exposed side of $A$ insert two vertices and give each a leg. This turns $A$ into an octagon and leaves the red ring edges in place. See [Figure 15](#fig:theta).

<a name="fig:theta"></a>

**Figure 15.** The two-flower web has three fitting orientations, one for each bold route from $B$ to $A$. Thus $h i=\pm3\,\operatorname{id}$ on the reduced matching. [Drawing](../../Hexagonal_webs.pdf#page=13)

<a name="statement-3A.1"></a>

**Definition 3A.1.** A marked chain $W_n$ consists of $n$ flowers joined as in [Figure 15](#fig:theta) together with a marking. In axial coordinates the centers are $(i,i)$, $0\le i<n$, and the six neighbor differences are $(\pm1,0),(0,\pm1),\pm(1,-1)$. Select the six neighbors of each center. Consecutive red rings share the edge between $(i,i+1)$ and $(i+1,i)$.

The marking means the following. At each join mark one of these two faces, top $\mathtt{T}$ or bottom $\mathtt{B}$. Subdivide its exposed side twice. Attach one leg to each new vertex and to every other bivalent perimeter vertex. The marked face is now an octagon.

The first flower has twelve legs. Each join adds four ordinary legs and two subdivision legs, giving $6n+6$ in all. The red faces of degree two and the marked octagons each have a gray pair. All other red faces have none. Each gray pair gives one matching arc. The gray pairs join consecutive legs and every vertex meets a selected face, so the matching $R_n$ obtained by reducing $W_n$ consists of $3n+3$ arcs. Its boundary orientations depend on the marks.

<a name="section-3B"></a>

### 3B. Reading the ladder

A red path through bivalent hexagons is directed from end to end. Contracting each such path to one edge turns the chain into a ladder, as in [Figure 16](#fig:chain).

<a name="fig:chain"></a>

**Figure 16.** Five flowers, marked top, bottom, top, bottom. Suppressing the bivalent red paths gives the ladder below. Its arrows show one of the thirteen fitting orientations. [Drawing](../../Hexagonal_webs.pdf#page=14)

For $n\ge3$ the contracted red graph has $n-1$ rungs and an extra route parallel to each end rung (see [Figure 16](#fig:chain)). The octagon needs two outgoing edges and its partner needs one. Thus a prefix of $j$ rungs has total outdegree $3j$ and contains $3j-1$ edges, for $1\le j<n-1$. Exactly one rail points out of the prefix.

Cut both rails between successive rungs. The state at this cut is $x=1$ if the top rail points right and $x=0$ if it points left. At an interior rung put $\varepsilon=1$ for a top mark and $0$ for a bottom mark. The indicator that the rung points down is $\varepsilon+x_{\rm left}-x_{\rm right}$. A transition is allowed when this indicator is $0$ or $1$. In the two interior matrices below, rows give the state on the left and columns the state on the right, in the order $0,1$. The end vectors count orientations of the two parallel routes. A superscript $\mathsf T$ transposes a row into a column.

<a name="eq:transfer"></a>

$$
\tag{3B.1} \begin{array}{c|ccc} \text{mark}&\text{left end}&\text{interior rung}&\text{right end}\\ \hline \text{top}&(1,2)&\mathsf{U}=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)&(2,1)^{\mathsf T}\\ \text{bottom}&(2,1)&\mathsf{D}=\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)&(1,2)^{\mathsf T}. \end{array}
$$

Multiplying the left row, the interior matrices and the right column gives the number of fitting orientations. Every such product is positive. Thus all the marked red graphs are exact.

<a name="statement-3B.2"></a>

**Example 3B.2.** The count in [Figure 16](#fig:chain) is $(1,2)\mathsf{D}\mathsf{U}(1,2)^{\mathsf T}=(3,5)(1,2)^{\mathsf T}=13$. With all marks on top the count is $(1,2)\mathsf{U}^{n-3}(2,1)^{\mathsf T}=n+1$. The cycle and theta graph give $2$ and $3$ when $n=1,2$.

<a name="prop:scalars"></a>

**Lemma 3B.3.** The absolute scalars of minimal exact paired red graphs in non-elliptic planar webs are precisely the integers at least two.

<a name="proof-prop:scalars"></a>

*Proof.*

For an all-top chain, orient the outer cycle of the ladder coherently and every rung from top to bottom. This gives a fitting orientation, also for the theta graph, whose two outer routes form the cycle. The outer cycle reaches every contracted vertex, and restoring the directed paths preserves strong connectivity. The single flower is already a directed cycle.

On any proper nonempty subset, the prescribed outdegrees sum to more than the number of internal edges. Indeed, the strongly connected orientation has at least one edge leaving the subset. Its internal edges therefore cannot supply all the required arrows. Thus the all-top chain is minimal and realizes $n+1$.

Conversely, a minimal exact red graph has a strongly connected fitting orientation, see ([Rob15](../paper.md#ref-Rob15), Lemma 4.14). Non-ellipticity forces each prescribed outdegree to be positive. Reverse a directed cycle to obtain a second orientation, and apply [(2C.4)](../paper.md#eq:robert). □

<a name="statement-3B.4"></a>

**Remark 3B.4.** If an exact red graph selects only hexagons, every vertex in a fitting orientation has outdegree one. Each component has a unique cycle, all tree edges point toward it, and the scalar has absolute value $2^{\#\mathrm{components}}$. The octagon in [Figure 15](#fig:theta) is what lets three appear.

<a name="section-3C"></a>

### 3C. Cutting off a prism

Glue the matching $R_n$ to the reflected chain $W_n$ to form the mixed closure $\overline W_n R_n$, and remove the boundary digons. A three-edge-cut removes one flower at a time. See [Figure 17](#fig:prism).

<a name="fig:prism"></a>

**Figure 17.** Cut the closed web along the dashed line. The three cut signs agree. Replacing the left piece by a tripod, in red on the right, removes one flower. [Drawing](../../Hexagonal_webs.pdf#page=15)

<a name="lem:chain-closure"></a>

**Lemma 3C.1.** For every marking, $\langle \overline W_n R_n\rangle$ is monic of degree $6n+6$. More precisely,

$$
\langle \overline W_n R_n\rangle=[2]^{3n+3}([2]^3+2[2])^{n-1}[3]([2]^4+2[2]^2).
$$

<a name="proof-lem:chain-closure"></a>

*Proof.*

Remove the $3n+3$ boundary digons. At a marked side this erases both new vertices, so the resulting web $Q_n$ is independent of the marks. We have $Q_1=P_6$. For $n\ge2$ make the cut in [Figure 17](#fig:prism), isolating the first inner hexagon and its five rim vertices. The web space on three equal signs is spanned by a tripod. Closing the piece by that tripod gives $P_6$, while the tripod closes with itself to give $[2][3]$. Hence

$$
\langle Q_n\rangle=\frac{\langle P_6\rangle}{[2][3]}\langle Q_{n-1}\rangle =([2]^3+2[2])\langle Q_{n-1}\rangle.
$$

Restoring the digons gives the asserted formula and degree. □

<a name="section-3D"></a>

### 3D. Why the foams are generators

Three all-top flowers give $h i=\pm4\,\operatorname{id}$. The index argument for one flower still allows each foam to be twice a generator. A coloring rules this out. The same coloring works for every chain, as in [Figure 18](#fig:colored-three).

<a name="fig:colored-three"></a>

**Figure 18.** Three all-top flowers. The two octagons are yellow. The long arcs have colors $\alpha=0$ and $\beta=1$, alternating across the red graph. A boundary leg and an edge between selected faces both have color $\zeta$. [Drawing](../../Hexagonal_webs.pdf#page=16)

For a web $U$ with reduction $R$ as in [Section 2C](../paper.md#sub:red-graph), $h:U\to R$ is the reduction foam and $i:R\to U$ is its reflection.

<a name="lem:pigments"></a>

**Lemma 3D.1.** Let the red graph be exact, paired and bipartite, with matching reduction $R$. Suppose each selected face has external degree zero or two. On every face of external degree two, the two gray ends cut off an arc containing no red contact. Call this arc short and its complement long. If $\langle \overline U R\rangle$ is monic of degree equal to the number of legs, $i$ and $h$ generate their integral degree-zero Hom groups.

<a name="proof-lem:pigments"></a>

*Proof.*

Use the universal foam relations over $\mathbb Z[a,b,c]$, with the parameters in degrees $2,4,6$. Circle, digon and square removal give a free graded mixed Hom with the same shifts as in [Lemma 2B.1](../paper.md#lem:mixed-hom), cf. ([MV07](../paper.md#ref-MV07), Lemma 2.9). There is one degree-zero generator and none below it. The parameters have positive degree and cannot contribute in degree zero, so setting $a=b=c=0$ is an isomorphism there. An integer dividing $i$ must divide its universal lift as well.

Choose the dot polynomial $P(X)=X(X-1)(X-\zeta)$ over $\mathcal O_3=\mathbb Z[\zeta]/(\zeta^2-\zeta+1)$. All root differences are units since $\zeta(1-\zeta)=1$. The three colors are the roots $0,1,\zeta$, and $X$ acts by a dot. We can thus project a strand onto any one of the three colors using $e_x=\prod_{y\ne x}(X-y)/(x-y)$. The two local evaluations in [Figure 19](#fig:local-colors) are units. The circle reads off the $X^2$ coefficient of $e_x$. For the zip followed by its reflection, the integral foam relation (RD) gives $\pm(x-y)$ on colors $x\ne y$ ([MV07](../paper.md#ref-MV07), Lemma 2.3 and the calculation after (9)). The only denominators in these evaluations come from the root differences in the projectors, all units in $\mathcal O_3$.

<a name="fig:local-colors"></a>

**Figure 19.** A zip followed by its reflection gives $\pm(x-y)$ for distinct colors. The gray legs of a digon agree, and closing a circle of color $x$ gives $\pm1/P'(x)$. [Drawing](../../Hexagonal_webs.pdf#page=16)

Use the bipartition to color the long arcs and circles $0$ or $1$. Give each short arc the other color and each gray strand the color $\zeta$. At a red contact the two smoothing strands now have distinct colors. Dot migration forces $\zeta$ on the restored edge. This determines the colors throughout the reduction, see ([Rob15](../paper.md#ref-Rob15), Definition 3.13). Unzipping a red edge preserves the branch colors, unzipping a digon leaves a gray strand and a circle, and the last steps cap the circles.

Let $E_U,E_R$ be the products of the edge projections. Dot migration lets us insert the induced projector at every intermediate web. In $E_Rh E_U i E_R$ we can therefore pair each step with its reflection, starting at $U$. Each pair contributes a unit, so the result is $uE_R$ for a unit $u\in\mathcal O_3$. Closing the colored matching gives a unit again. Any integer dividing $i$ divides this evaluation. Since $\mathcal O_3$ is free on $1,\zeta$ over $\mathbb Z$, that integer is $\pm1$. Reflect to get the assertion for $h$. □

For $W_n$ the red graph is a union of even cycles glued along edges. At an ordinary ring face the short arc is the middle of its three exposed sides. At a marked join it is the middle third of the subdivided side. Its unmarked neighbor gives a circle. Thus [Lemma 3C.1](#lem:chain-closure) and [Lemma 3D.1](#lem:pigments) apply to every marking. In particular the full matrix for [Figure 18](#fig:colored-three) is $\pm4$.

<a name="section-3E"></a>

### 3E. The endomorphism ring

Choose the sign of $h$ so that $h i=\lambda\,\operatorname{id}_{R_n}$, where $\lambda$ is the positive orientation count. The other composite, $z=ih$, is an endomorphism of $W_n$.

<a name="thm:chain-order"></a>

**Lemma 3E.1.** We have $\operatorname{End}^0(W_n)\mathrel{\cong}\mathbb Z[z]/(z^2-\lambda z)$. Over a field, $W_n$ is indecomposable if the characteristic divides $\lambda$. Otherwise it has two nonisomorphic indecomposable summands, $R_n$ and its complement.

<a name="proof-thm:chain-order"></a>

*Proof.*

The picture explains the relation $z^2=\lambda z$.

[Drawing](../../paper/figures/endomorphism-stack.pdf)

In more detail, the double calculation in [Appendix C](../paper.md#app:double) gives $\operatorname{End}^{<0}(W_n)=0$ and $\operatorname{rank}\operatorname{End}^0(W_n)=2$. Thus degree-zero endomorphisms lift uniquely to the universal category, as in [Lemma 3D.1](#lem:pigments). The boundary colors on $E_{W_n}$ force the matching projection $E_{R_n}$ in a composite through $R_n$. These are the edge-color projectors from the preceding proof. Hence

$$
E_{R_n}h E_{W_n} z E_{W_n} i E_{R_n}=(E_{R_n}h E_{W_n} i E_{R_n})^2=u^2 E_{R_n}.
$$

Closing the matching again gives a unit, so $z$ is primitive.

Over $\mathbb Q$ the projector $z/\lambda$ splits off $R_n$. Its complement is nonzero since $W_n$ and $R_n$ have degree-zero endomorphism ranks two and one. Thus $1,z$ span the rational algebra $\mathbb Q^2$, where they are $(1,1)$ and $(\lambda,0)$. Each integral endomorphism satisfies the monic characteristic polynomial of its regular action, so both its coordinates are integers.

Let $g\mathbb Z$ be the subgroup of differences of the two coordinates of integral endomorphisms. Subtracting diagonal elements gives $(g,0)$ in the ring. Hence $g\mid\lambda$, and the primitivity of $(\lambda,0)$ forces $g=\lambda$. Thus $1,z$ generate the ring, with $z^2=\lambda z$. Over a field this ring is local when $\lambda=0$ and a product of two fields otherwise. In the latter case the two unshifted projectors are $z/\lambda$ and $1-z/\lambda$. □

<a name="section-3F"></a>

### 3F. How short can a chain be?

A chain in the following two results has only ordinary joins. The extra rail hexagon in [Section 3G](#sub:binary) will give a different way to shorten it.

<a name="thm:prime"></a>

**Lemma 3F.1.** Every $n_0\ge2$ occurs as the full pairing $(\pm n_0)$ of a marked chain. For large $n_0$, $O(\log n_0\log\log n_0)$ flowers suffice, and $O(\log p)$ suffice for a density-one set of primes $p$. The bounds also hold with all legs positive and the reduction a product of consecutive tripods.

<a name="proof-thm:prime"></a>

*Proof.*

First take $n_0-1$ all-top flowers. The count is $n_0$, and [Lemma 3D.1](#lem:pigments) gives the full pairing.

For the size bound, choose a reduced fraction with numerator $n_0$ and write $n_0/s=[a_1;\ldots,a_k]$ for its continued fraction. Let $S$ exchange the two coordinates. Write $e_1,e_2$ for the standard basis columns. Then $n_0$ is the top-left entry of $\prod_j \mathsf{U}^{a_j}S$. Since $S\mathsf{U}S=\mathsf{D}$, this is an alternating word in powers of $\mathsf{U},\mathsf{D}$, evaluated against $e_1$ if $k$ is even and $e_2$ if $k$ is odd. We may suppose the end digits are at least two: replace $n_0/s$ by $n_0/(n_0-s)$ if the first digit is one, and absorb a final one into the preceding digit. When $k\ge2$, take $e_1^{\mathsf T}\mathsf{U}^2=(1,2)$ as the initial row and $\mathsf{D}^2e_1=(1,2)^{\mathsf T}$ or $\mathsf{U}^2e_2=(2,1)^{\mathsf T}$ as the final column in [(3B.1)](#eq:transfer). This uses $\sum_j a_j-1$ flowers. If $k=1$, the all-top chain already has that length.

Aistleitner, Borda and Hauke find reduced fractions of denominator $n_0$ with digit sum $O(\log n_0\log\log n_0)$ ([A+24](../paper.md#ref-ABH24), corollary to Theorem 1). Take reciprocals. For a density-one set of primes the partial quotients may be bounded uniformly ([Wil17](../paper.md#ref-Wil17), Appendix A, Corollary A.3). Fibonacci growth of the continuant then gives digit sum $O(\log p)$. The two end adjustments preserve these bounds.

Let $n$ be the number of flowers in the chosen chain. For an all-positive boundary, graft a fork to each negative end of $W_n$ and $R_n$ as in [Figure 20](#fig:fork-arc). Each arc of $R_n$ becomes a tripod, giving $3n+3$ consecutive tripods on $9n+9$ legs. Each fork adds a leg and a digon to the mixed and reduced self-closures. Their normalized brackets gain a factor $v[2]=1+v^2$, so the degree-zero ranks stay one. The extended foams have the same scalar. Graft the reflected forks back. Integral digon removal gives two shifted copies of each old negative strand. Between corresponding summands the extended foam restricts to the original generator, so it is primitive. □

<a name="fig:fork-arc"></a>

**Figure 20.** A fork at the negative end turns one matching arc into an all-positive tripod. Grafting the reflected fork onto the two new ends gives a digon. Removing it recovers the arc in shifts $-1$ and $1$. [Drawing](../../Hexagonal_webs.pdf#page=18)

<a name="statement-3F.2"></a>

**Example 3F.2.** The continued fraction $[2;1^{42},2]$, with $42$ consecutive ones, gives the Fibonacci number $F_{47}=2\,971\,215\,073$ on $45$ flowers.

Write $v_p(n_0)$ for the exponent of $p$ in a nonzero integer $n_0$.

<a name="cor:log-prime"></a>

**Lemma 3F.3.** For $n_0\ge2$, an ordinary chain of $O(\log n_0)$ flowers has full pairing $(\pm\lambda)$ with $v_p(\lambda)=v_p(n_0)$ at every $p\mid n_0$. This also holds with all legs positive.

<a name="proof-cor:log-prime"></a>

*Proof.*

Put $L=n_0\prod_{p\mid n_0}p\le n_0^2$. Every element of $\operatorname{SL}_2(\mathbb Z/L\mathbb Z)$ is represented by a positive word in $\mathsf{U},\mathsf{D}$ (with no inverse letters) of length $O(\log n_0)$. For prime modulus this positive-word argument appears in ([BT26](../paper.md#ref-BT26)). Indeed, Selberg expansion for $\mathsf{U}^{\pm1},\mathsf{D}^{\pm1}$ gives growth for the positive and negative balls separately, since $|gA\setminus A|=|g^{-1}A\setminus A|$ by ([Lub12](../paper.md#ref-Lub12), Corollary 2.13). The positive ball from the identity and the negative ball from the target each exceed half the group in $O(\log n_0)$ steps, so they meet.

Take top and bottom end marks, giving $\lambda=(\mathsf{U}^2M\mathsf{D}^2)_{11}$ in [(3B.1)](#eq:transfer). Here $M$ is the product of the matrices for the interior rungs. Choose $M$ to represent $\mathsf{U}^{-2}\left(\begin{smallmatrix}n_0&-1\\1&0\end{smallmatrix}\right)\mathsf{D}^{-2}$ modulo $L$. Then $\lambda\equiv n_0\pmod{p^{v_p(n_0)+1}}$ for each $p\mid n_0$. Apply [Lemma 3D.1](#lem:pigments) and graft forks as above. □

<a name="prop:size"></a>

**Lemma 3F.4.** The largest scalar of an $n$-flower chain is the Fibonacci number $F_{n+2}$ (with $F_1=F_2=1$). In a connected non-elliptic planar web with $b$ legs, each odd prime divisor of an exact red graph scalar is $\leq 2^{b-2}$.

<a name="proof-prop:size"></a>

*Proof.*

Sort the initial row as $1,2$. Each interior matrix adds one entry to the other. After $j$ steps the sorted coordinates are at most $F_{j+2},F_{j+3}$. Keeping the larger entry each time attains both. The best end mark gives $F_{j+2}+2F_{j+3}=F_{j+5}$, with $j=n-3$. The cycle and theta graph settle $n=1,2$.

For a connected red component $G$, put $\kappa(G)=\sum_f(k_f-3)$, summed over its selected $2k_f$-gons. Summing outdegrees gives $|E(G)|=|V(G)|+\kappa(G)$. Orient the $1+\kappa(G)$ edges outside a spanning tree. Removing leaves then forces every tree edge, so the scalar of $G$ is at most $2^{1+\kappa(G)}$.

All bounded faces have at least six sides. If $d_\infty$ is the length of the outer face walk, Euler's formula and trivalence give

$$
\kappa(G)\le \sum_{f\text{ bounded}}(k_f-3)=2b-3-d_\infty/2\le b-3,
$$

since each leg occurs twice on the outer walk. The full scalar is the product of the component counts. A prime divisor divides one of them. □

In particular a prime $p$ occurs to valuation one already on a chain of logarithmic boundary size (take $n_0=p$ in [Lemma 3F.3](#cor:log-prime)). The order in $\log p$ is optimal.

<a name="sub:binary"></a> <a name="section-3G"></a>

### 3G. A hexagon on one rail

Recall that the two entries of a transfer row count partial orientations with the top rail pointing left and right, respectively. A bottom-marked interior rung sends $(s,1)$ to $(s+1,1)$. The extra hexagon in [Figure 21](#fig:rail-choices) lets the same chain double a number.

<a name="fig:rail-choices"></a>

**Figure 21.** Read the top rail from left to right. A leftward rail has two extensions across the hexagon, a rightward rail has one. The filled vertex $X$ needs two outgoing arrows, the open vertex $Y$ one. [Drawing](../../Hexagonal_webs.pdf#page=18)

Insert red vertices $X,Y$, in that order, on a top rail between rungs. Keep the edge $XY$ and add a second path from $X$ to $Y$ around the outside of the rail. Its five edges complete the hexagon. Prescribe outdegree two at $X$ and one at $Y$ and at the four new bivalent vertices. Each route between $X$ and $Y$ is coherently oriented. The rail therefore leaves the hexagon in the direction in which it entered. The three choices in the picture give the transfer matrix $\mathsf{A}=\operatorname{diag}(2,1)$ in the state order of [(3B.1)](#eq:transfer). Thus the two moves on a row are

$$
(s,1)\mathsf{A}=(2s,1),\qquad (s,1)\mathsf{D}=(s+1,1).
$$

We write $A,D$ for the corresponding moves. For successive $A$'s, use the remaining exterior edge towards the next base vertex.

<a name="ex:binary-thirteen"></a>

**Example 3G.1.** To make $13$, write $13-2=1011_2$. The initial $10$ gives the row $(2,1)$. Each remaining bit is a $1$, so double and add one twice. The first entry runs through

$$
2\xrightarrow{A}4\xrightarrow{D}5\xrightarrow{A}10\xrightarrow{D}11.
$$

The right cap evaluates $(11,1)(1,2)^{\mathsf T}=13$. The two $A$'s and two $D$'s are visible in [Figure 22](#fig:binary).

<a name="fig:binary"></a>

**Figure 22.** The red graph for $13$ and its $56$-leg web $W_{13}^{\mathrm b}$. In the upper picture the two hexagons above the rail double the first entry. Filled vertices have outdegree two, all others have outdegree one. Below, each pair of neighboring legs comes from a single corner. [Drawing](../../Hexagonal_webs.pdf#page=19)

We now start with the red graph and build the web around it. The graph dissects a polygon. Inserting a hexagon lengthens its neighbor by two sides, so every cell has even perimeter at least six. At a vertex of degree $d$, mark the corner if its prescribed outdegree is $d-1$. An unmarked corner has prescribed outdegree $d-2$. Cf. [Figure 23](#fig:red-corner).

<a name="fig:red-corner"></a>

**Figure 23.** A corner between cells $C_1,C_2$ gives a hexagon. Marking the corner adds two legs and makes it an octagon. [Drawing](../../Hexagonal_webs.pdf#page=19)

Draw a cycle inside each cell and a rim cycle outside the polygon, with one vertex opposite each side. Across each side join the two facing vertices. This gives a closed trivalent web $Q$. Around a degree-$d$ corner its face alternates $d$ joining edges with $d$ cycle edges. Its $2d$ sides require $d-2$ outgoing red arrows by [Definition 2C.2](../paper.md#def:red-fitting). At a marked corner subdivide the rim edge twice and give each new vertex a leg. This makes $2d+2$ sides and raises the requirement to $d-1$.

Select the faces around the corners. The faces at $u$ and $v$ share the joining edge across $uv$ exactly when $uv$ is a side of the dissection. This recovers the red graph. Each bivalent corner is marked, and the other bounded faces are the polygon cells. Hence the web is connected, bipartite and non-elliptic. Each marked corner reduces to one arc. For $13$, all $22$ bivalent corners and six of the twelve trivalent corners are marked. These are the $28$ arcs on the $56$ legs of [Figure 22](#fig:binary).

<a name="lem:polygon-closure"></a>

**Lemma 3G.2.** For such a dissection with $V$ vertices, $F$ cells and an orientation with the prescribed outdegrees, the web has $2(V-F+1)$ legs. The absolute entry of its full integral degree-zero pairing with the matching is the number of fitting orientations.

<a name="proof-lem:polygon-closure"></a>

*Proof.*

Write $s$ for the number of marked vertices and $E$ for the number of edges. Summing outdegrees gives $E=2E-2V+s$. Euler's formula then gives $s=V-F+1$.

The mixed closure has $s$ boundary digons. Removing them leaves $Q$. The adjacency graph of the polygon cells is a tree. A leaf of perimeter $\ell$ cuts off a cycle and $\ell-1$ vertices of the outer rim along three edges, as in [Figure 17](#fig:prism). Their three signs agree by conservation. Closing this piece with a tripod gives the prism $P_\ell$, and replacing it by the tripod removes the leaf. Thus

$$
\langle Q\rangle=[2][3]\prod_f\frac{\langle P_{\ell_f}\rangle}{[2][3]}, \qquad \sum_f\ell_f=V+2(F-1).
$$

The prism recurrence in [Section 2](../paper.md#sec:flower) makes $\langle P_\ell\rangle$ monic of degree $\ell$ for even $\ell\ge6$. Hence $\langle Q\rangle$ is monic of degree $3+\sum_f(\ell_f-3)=s$. Restoring the digons gives a monic mixed bracket of degree $2s$. The dissection is bipartite, and each gray pair cuts off a short outer arc. By [Lemma 3D.1](#lem:pigments) the two reduction foams are integral generators. Their composite is given by [(2C.4)](../paper.md#eq:robert). □

Conversely, the spanning-tree bound in the proof of [Lemma 3F.4](#prop:size) gives $n\le 2^{b-2}$ for a connected exact red graph. Grafting the forks of [Lemma 3F.1](#thm:prime) gives the all-positive version. The endomorphism ring follows in [Lemma 3G.3](#cor:binary-order).

<a name="proof-thm:integer-pairings"></a>

*Proof of [Theorem 1B.1](../paper.md#thm:integer-pairings).*

For $n=2,3$ take the one- and two-flower webs, respectively. For $n\ge4$ mark all the rungs on the bottom, including both ends. Start with $(2,1)$ and read $n-2$ in binary. Its first two bits are $10$ or $11$. For $10$ keep the initial row, and for $11$ apply $D$. For each further bit apply $A$ if it is zero and $AD$ if it is one. After reading a prefix of value $s$ the row is $(s,1)$. The right cap pairs $(s,1)$ with $(1,2)^{\mathsf T}$. This adds two, giving the desired pairing by [Lemma 3G.2](#lem:polygon-closure).

Reflect the strongly connected fitting orientation of the all-top chain from [Lemma 3B.3](#prop:scalars). Each inserted hexagon retains a route in the old rail direction. The other route either runs parallel to it or completes a directed cycle, so all new vertices belong to the same strongly connected component. Every proper nonempty vertex subset therefore has an outgoing edge. As in [Lemma 3B.3](#prop:scalars), this proves minimality.

If $n-2$ has $j$ bits, the construction uses $j-2$ letters $A$ and at most $j-1$ letters $D$. The initial three flowers have $24$ legs, and $A,D$ add ten and six legs, respectively. Thus $b\le16j-2$, and the number of faces is also $O(j)$. Write $W_n^{\mathrm b},R_n^{\mathrm b}$ for this web and its matching, including the one- and two-flower webs for $n=2,3$. The subscript counts fitting orientations in $W_n^{\mathrm b},R_n^{\mathrm b}$ and flowers in $W_n,R_n$. This proves [Theorem 1B.1](../paper.md#thm:integer-pairings). □

<a name="cor:binary-order"></a>

**Lemma 3G.3.** For the binary web $W_n^{\mathrm b}$, put $z=ih$ as for an ordinary chain. Then

$$
\operatorname{End}^{<0}(W_n^{\mathrm b})=0,\qquad \operatorname{End}^0(W_n^{\mathrm b})\cong\mathbb Z[z]/(z^2-nz).
$$

Over a field, $W_n^{\mathrm b}$ is indecomposable if the characteristic divides $n$. Otherwise it has two indecomposable summands, the matching $R_n^{\mathrm b}$ and its complement.

<a name="proof-cor:binary-order"></a>

*Proof.*

The bracket of the double has degree equal to the number of legs and leading coefficient two (see [Appendix CD](../paper.md#app:four-rails)). Thus [Lemma 2B.1](../paper.md#lem:mixed-hom) gives degree-zero rank two and vanishing in negative degree. Normalize $h i=n\,\operatorname{id}_{R_n^{\mathrm b}}$. The pigment calculation of [Lemma 3D.1](#lem:pigments) and the order argument of [Lemma 3E.1](#thm:chain-order) now apply to $z=ih$. □
