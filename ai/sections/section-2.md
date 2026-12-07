[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=8)

<a name="sec:flower"></a> <a name="section-2"></a>

## 2. The flower

For the $\mathfrak{sl}_3$ webs, foams and the red graphs used here, see ([Kup96](../paper.md#ref-Kup96), [Kho04](../paper.md#ref-Kho04), [Rob15](../paper.md#ref-Rob15)).

<a name="section-2A"></a>

### 2A. Two ways around a flower

For the flower $W$ and the matching $R$ of [Figure 1](../paper.md#fig:flower), write $\operatorname{Hom}^0$ and $\operatorname{End}^0$ for the degree-zero maps. Consider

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

**Figure 7.** The three Kuperberg bracket relations inside a disk. Filled vertices are sources and open vertices are sinks. Here $[2]=v+v^{-1}$ and $[3]=v^2+1+v^{-2}$. [Drawing](../../Hexagonal_webs.pdf#page=8)

A foam $F:W\to V$ has $W$ at the bottom and $V$ at the top. In [Figure 8](#fig:background-foam) each edge sweeps out a facet, and the vertex sweeps out the seam where all three meet. A dot on a facet has degree two. Stacking $G$ on top of $F$ gives $GF$. To reflect a foam, turn it upside down and reverse the facet orientations, keeping the boundary arrows fixed. We use the integral graded foam category of ([Kho04](../paper.md#ref-Kho04)), allow grading shifts and split idempotents. Over a ring $A$ we tensor the Hom groups with $A$.

<a name="fig:background-foam"></a>

**Figure 8.** In the identity foam $Y\times[0,1]$, the vertex of the tripod $Y$ traces the red seam. On the right, glue the cap to the dotted cup along the dashed circle. The resulting one-dot sphere evaluates to zero. [Drawing](../../Hexagonal_webs.pdf#page=9)

An example of a foam is the (un)zip given as a movie in [Figure 9](#fig:background-zip).

<a name="fig:background-zip"></a>

**Figure 9.** Three slices of a zip. The seam reaches its lowest point at $t=0$. Above it, each slice meets the seam twice, once at the source and once at the sink. Read backwards for an unzip. [Drawing](../../Hexagonal_webs.pdf#page=9)

To compute $\operatorname{Hom}(W,V)$, reflect $W$, reverse its arrows and glue it to $V$ along their common $b$ boundary legs. Write $\overline W V$ for this closed web and $\langle \overline W V\rangle$ for its bracket, the Laurent polynomial evaluated using the relations in [Figure 7](#fig:background-web), with empty diagram $1$.

For a single arc $I$ the closure is a circle and $b=2$. Strips with zero, one or two dots form a basis of $\operatorname{End}(I)$. Its graded rank is

$$
\text{zero, one or two dots: }
 \qquad 1+v^2+v^4=v^2[3].
$$

On four legs we can close the same matching in two ways, as in [Figure 10](#fig:matching-closures).

<a name="fig:matching-closures"></a>

**Figure 10.** Glue the reflected $A$ below the dashed line. Closing it with $A$ gives two circles, with $B$ one. The graded ranks of $\operatorname{End}(A)$ and $\operatorname{Hom}(A,B)$ are $v^4[3]^2$ and $v^4[3]$, respectively. [Drawing](../../Hexagonal_webs.pdf#page=9)

<a name="lem:mixed-hom"></a>

**Lemma 2B.1.** Let $W$ and $V$ share a signed boundary with $b$ legs. The integral group $\operatorname{Hom}(W,V)$ is graded free of rank polynomial $v^b\langle \overline W V\rangle$. If the bracket is monic of degree $b$, $\operatorname{Hom}(W,V)$ and $\operatorname{Hom}(V,W)$ have rank one in degree zero and vanish below it.

<a name="proof-lem:mixed-hom"></a>

*Proof.*

Bending the boundary identifies $\operatorname{Hom}(W,V)$ with the state group of $\overline W V$ shifted up by $b$ ([M+14](../paper.md#ref-MPT14), Definition 3.1 and Lemma 3.7). The same bending works over $\mathbb Z$, where the state group is free of graded rank $\langle \overline W V\rangle$ ([Kho04](../paper.md#ref-Kho04), Corollary 2). The bracket is unchanged on exchanging $W$ and $V$ and is symmetric under $v\mapsto v^{-1}$. If its highest term is $v^b$, its lowest is $v^{-b}$. After the shift, both graded ranks therefore start with $1$ in degree zero.

<a name="sub:red-graph"></a> <a name="section-2C"></a>

### 2C. Building a red graph

Which faces can we shade? The six petals in [Figure 1](../paper.md#fig:flower) obey a rule at each vertex, specified in [Figure 11](#fig:red-selection).

<a name="fig:red-selection"></a>

**Figure 11.** One selected face leaves a gray end. Two force a red edge. With three, the crossed edges of the web would meet at the vertex. [Drawing](../../Hexagonal_webs.pdf#page=10)

The following is ([Rob15](../paper.md#ref-Rob15), Definition 3.1).

<a name="def:red-graph"></a>

**Definition 2C.1.** Choose a nonempty set of bounded disk faces of $W$, leaving at least one sector unshaded at every vertex. Put a red vertex in each chosen face and a red edge across every side shared by two chosen faces. This is the red graph $G$.

At a selected $2k$-gon $f$, let $d$ be its degree in $G$. The $d$ crossed sides have disjoint endpoints. At each of the remaining $2k-2d$ vertices, the half-edge sticking out of $f$ lies on no selected face boundary. These are the gray half-edges at $f$. Their number is its external degree. Pair them at each face, one pointing in and one pointing out, to obtain a paired red graph. In our constructions each selected face has zero or two gray ends, so the pairing is forced. See [Figure 12](#fig:background-reduction).

<a name="fig:background-reduction"></a>

**Figure 12.** The foam $p$ for the flower. Unzip the six web edges crossed by the red cycle. Each shaded face becomes a digon. At $f$, removing the digon joins $a$ to $b$. [Drawing](../../Hexagonal_webs.pdf#page=10)

For the reduced web $R$, erase the boundaries of the selected faces and join the gray pairs. For the foam $p:W\to R$, unzip the crossed web edges as in [Figure 9](#fig:background-zip), read backwards. These unzips are disjoint. A face with two gray ends gives a digon to remove, and a face with none gives a circle to cap. In Robert’s general construction four gray ends give a square, resolved according to the pairing. Reflect the foam to get $i:R\to W$, cf. ([Rob15](../paper.md#ref-Rob15), Definitions 3.12–3.13). The following is ([Rob15](../paper.md#ref-Rob15), Definitions 3.3 and 4.9).

<a name="def:red-fitting"></a>

**Definition 2C.2.** Give the red edges arrows. The level of a selected $2k$-gon $f$ is $\ell(f)=2-k+\operatorname{outdeg}(f)$. The total level is the sum over the selected faces. An orientation is fitting if all levels are nonnegative. A graph admitting one is admissible. An admissible graph is exact if its total level is zero, and minimal if no proper nonempty subset of its vertices induces an admissible graph.

Each red edge contributes once to the total outdegree. Hence the total level is independent of the arrows. In an exact graph every fitting orientation has level zero at every face. A hexagon needs one outgoing arrow, an octagon two. See [Figure 13](#fig:red-fit).

<a name="fig:red-fit"></a>

**Figure 13.** Every petal on the left sends out one arrow. Reversing the top edge gives levels $+1$ and $-1$. Only the two cyclic orientations fit. The cycle is minimal. Any proper nonempty subset induces a forest, with too few edges to supply one outgoing arrow per hexagon. [Drawing](../../Hexagonal_webs.pdf#page=10)

<a name="prop:red-count"></a>

**Lemma 2C.3.** For an exact paired red graph in a non-elliptic web, $i$ and $p$ have degree zero and

<a name="eq:robert"></a>

**Equation 2C.4.**

$$
pi=\pm\#\{\text{fitting orientations of }G\}\,\operatorname{id}_R .
$$

<a name="proof-prop:red-count"></a>

*Proof.*

Resolve each red edge in the composite $R\xrightarrow{i}W\xrightarrow{p}R$. The two choices give the two directions of that edge. A nonfitting term vanishes, and each fitting term gives the identity cylinder on $R$ with the same overall sign ([Rob15](../paper.md#ref-Rob15), Lemmas 3.20–3.23). Freeness in [Lemma 2B.1](#lem:mixed-hom) carries Robert’s calculation from $\mathbb Q$ to $\mathbb Z$, also inside a larger web.

If $pi=c\,\operatorname{id}_R$ and $c$ is invertible, then $ip/c$ projects $W$ onto $R$.

<a name="sub:integral-pairing"></a> <a name="section-2D"></a>

### 2D. The integral pairing

Close the flower with its six arcs to find the ranks of the mixed Hom groups. See [Figure 14](#fig:flower-prism).

<a name="fig:flower-prism"></a>

**Figure 14.** Closing the flower with its matching puts one digon on each side of the outer hexagon. Each red arc belongs to the matching. Removing the six digons leaves the hexagonal prism. [Drawing](../../Hexagonal_webs.pdf#page=11)

<a name="proof-thm:flower-pairing"></a>

*Proof of [Lemma 2A.1](#thm:flower-pairing).*

Apply [Lemma 2C.3](#prop:red-count) to the six petals. The two orientations in [Figure 1](../paper.md#fig:flower) give $pi=\pm2\,\operatorname{id}_R$.

It remains to find the integral generators. By [Figure 14](#fig:flower-prism), $\langle \overline W R\rangle=[2]^6\langle P_6\rangle$, where $P_j$ denotes the closed prism on $j$ rungs. Resolve a side square. One term removes two rungs. The other has doubled end rungs and reduces by $j-2$ digon removals. Thus

$$
\langle P_2\rangle=[2]^2[3],\qquad
 \langle P_j\rangle=\langle P_{j-2}\rangle+[2]^{j-2}[3]\quad(j\ge4\text{ even}).
$$

The mixed bracket $[2]^6[3]([2]^4+2[2]^2)$ is monic of degree twelve. By [Lemma 2B.1](#lem:mixed-hom), each degree-zero mixed group is a copy of $\mathbb Z$. The double of $R$ is six circles, so $\operatorname{End}^0(R)=\mathbb Z\,\operatorname{id}_R$. Reflection gives $p$ and $i$ the same index $d$ in their respective groups. Hence $d^2\mid2$ and $d=1$.

Over a field the rank of this pairing counts unshifted copies of $R$. A shifted copy would require a negative-degree mixed map.

Over $\mathbb Q$ this gives Khovanov and Kuperberg’s smallest noncanonical web, with decomposition $W=(W-R)+R$, see ([KK99](../paper.md#ref-KK99), Theorem 4).
