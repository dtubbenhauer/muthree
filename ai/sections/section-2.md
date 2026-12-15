[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=9)

<a name="sec:flower"></a> <a name="section-2"></a>

## 2. The flower

For the original constructions of the $\mathfrak{sl}_3$ webs, foams and red graphs used here, see ([Kup96](../paper.md#ref-Kup96), [Kho04](../paper.md#ref-Kho04), [Rob15](../paper.md#ref-Rob15)). [Appendix D](../paper.md#app:foam-relations) contains a cheat sheet of the relations used in this paper.

<a name="section-2A"></a>

### 2A. Two ways around a flower

For the flower $W$ and the matching $R$ of [Figure 1](../paper.md#fig:flower), write $\operatorname{Hom}^0$ and $\operatorname{End}^0$ for the degree-zero maps. Recall that $h:W\to R$ is the reduction and $i:R\to W$ its reflection. Consider

$$
\operatorname{Hom}^0(R,W)\times\operatorname{Hom}^0(W,R)\longrightarrow\operatorname{End}^0(R), \qquad (F,G)\longmapsto GF .
$$

The target is $\mathbb Z\,\operatorname{id}_R$. The pair $(i,h)$ maps to $\pm2\,\operatorname{id}_R$. We show that $i$ and $h$ each generate their integral Hom group in degree zero. We write $k$ for the one-by-one matrix $(k)$.

<a name="thm:flower-pairing"></a>

**Lemma 2A.1.** The integral degree-zero composition pairing for $W$ and $R$ has matrix $\pm2$ and cokernel $\mathbb Z/2\mathbb Z$. Over a field of characteristic two, $R$ does not split off $W$. In every other characteristic it occurs once, unshifted.

We will prove this in [Section 2D](#sub:integral-pairing).

<a name="sub:webs-and-foams"></a> <a name="section-2B"></a>

### 2B. Webs and foams

At a vertex of a $\mathfrak{sl}_3$ web, all three arrows point in or all three point out. A boundary leg pointing out of the web is positive, and one pointing in is negative. A web is non-elliptic when none of the three rules in [Figure 7](#fig:background-web) applies, that is, when there is no circle component, internal digon or internal square.

<a name="fig:background-web"></a>

**Figure 7.** The three Kuperberg bracket relations inside a disk. Filled vertices are sources and open vertices are sinks. Here $[2]=v+v^{-1}$ and $[3]=v^2+1+v^{-2}$. The exponent of $v$ records degree. [Drawing](../../Hexagonal_webs.pdf#page=9)

A foam $F:U\to V$ between webs has $U$ at the bottom and $V$ at the top. In [Figure 8](#fig:background-foam) each edge sweeps out a facet, and the vertex sweeps out the seam where all three meet. A dot on a facet has degree two. Stacking $G$ on top of $F$ gives $GF$. To reflect a foam, turn it upside down and reverse the facet orientations, keeping the boundary arrows fixed. We use the integral graded foam category of ([Kho04](../paper.md#ref-Kho04)), allow grading shifts and split idempotents. Over a ring $A$ we tensor the Hom groups with $A$.

<a name="fig:background-foam"></a>

**Figure 8.** In the identity foam $Y\times[0,1]$, the vertex of the tripod $Y$ traces the red seam. On the right, glue the cap to the dotted cup along the dashed circle. The resulting one-dot sphere evaluates to zero. [Drawing](../../Hexagonal_webs.pdf#page=10)

An example of a foam is the (un)zip given as a movie in [Figure 9](#fig:background-zip).

<a name="fig:background-zip"></a>

**Figure 9.** The zip foam and three horizontal slices. The red seam reaches its lowest point at $t=0$. Above it, each slice meets the seam twice, once at the source and once at the sink. Read backwards for an unzip. [Drawing](../../Hexagonal_webs.pdf#page=10)

To compute $\operatorname{Hom}(U,V)$, reflect $U$, reverse its arrows and glue it to $V$ along their common $b$ boundary legs. Write $\overline U V$ for this closed web and $\langle \overline U V\rangle$ for its bracket, the Laurent polynomial evaluated using the relations in [Figure 7](#fig:background-web), with empty diagram $1$. When $V=U$, we call $\overline U U$ the double of $U$.

For a single arc $I$ the closure is a circle and $b=2$. Strips with zero, one or two dots form a basis of $\operatorname{End}(I)$. In a graded rank, the coefficient of $v^j$ is the rank of the degree-$j$ group. Its graded rank is

[Arc basis](../../paper/figures/arc-basis.tex)

$$
\qquad 1+v^2+v^4=v^2[3].
$$

On four legs we can close the same matching in two ways, as in [Figure 10](#fig:matching-closures).

<a name="fig:matching-closures"></a>

**Figure 10.** Glue the reflected $A$ below the dashed line. Closing it with $A$ gives two circles, with $B$ one. The graded ranks of $\operatorname{End}(A)$ and $\operatorname{Hom}(A,B)$ are $v^4[3]^2$ and $v^4[3]$, respectively. In the enlarged saddle, gray-green lies above the teal critical slice and blue below. The saddle bends to a disk filling $\overline A B$. With zero, one or two dots it gives a basis of $\operatorname{Hom}(A,B)$. [Drawing](../../Hexagonal_webs.pdf#page=10)

<a name="lem:mixed-hom"></a>

**Lemma 2B.1.** Let $U$ and $V$ share a signed boundary with $b$ legs. The integral group $\operatorname{Hom}(U,V)$ is graded free of rank polynomial $v^b\langle \overline U V\rangle$. If the bracket is monic of degree $b$, $\operatorname{Hom}(U,V)$ and $\operatorname{Hom}(V,U)$ have rank one in degree zero and vanish below it.

<a name="proof-lem:mixed-hom"></a>

*Proof.*

Bending the boundary identifies $\operatorname{Hom}(U,V)$ with the state group of $\overline U V$ shifted up by $b$. This is the group of foams from the empty web to $\overline U V$ modulo the foam relations ([M+14](../paper.md#ref-MPT14), Definition 3.1 and Lemma 3.7). The same bending works over $\mathbb Z$, where the state group is free of graded rank $\langle \overline U V\rangle$ ([Kho04](../paper.md#ref-Kho04), Corollary 2). The bracket is unchanged on exchanging $U$ and $V$ and is symmetric under $v\mapsto v^{-1}$. If its highest term is $v^b$, its lowest is $v^{-b}$. After the shift, both graded ranks therefore start with $1$ in degree zero. □

<a name="sub:red-graph"></a> <a name="section-2C"></a>

### 2C. Building a red graph

Which faces can we shade? The six petals in [Figure 1](../paper.md#fig:flower) obey a rule at each vertex, specified in [Figure 11](#fig:red-selection).

<a name="fig:red-selection"></a>

**Figure 11.** One selected face leaves a gray end. Two force a red edge. With three, the crossed edges of the web would meet at the vertex. [Drawing](../../Hexagonal_webs.pdf#page=11)

The following is ([Rob15](../paper.md#ref-Rob15), Definition 3.1).

<a name="def:red-graph"></a>

**Definition 2C.1.** Choose a nonempty set of bounded disk faces of a web $U$, leaving at least one sector unshaded at every vertex. Put a red vertex in each chosen face and a red edge across every side shared by two chosen faces. This is the red graph $G$.

At a selected $2k$-gon $f$, let $d$ be its degree in $G$. The $d$ crossed sides have disjoint endpoints. At each of the remaining $2k-2d$ vertices, the half-edge sticking out of $f$ lies on no selected face boundary. These are the gray half-edges at $f$. Their number is its external degree. Pair them at each face, one pointing in and one pointing out, to obtain a paired red graph. In our constructions each selected face has zero or two gray ends, so the pairing is forced. See [Figure 12](#fig:background-reduction).

<a name="fig:background-reduction"></a>

**Figure 12.** The flower foam $h\colon W\to R$. The petal $f$ is gray-green in both the web and the foam. At the six low red arches, the web edges crossed by the red cycle unzip. Each petal becomes a digon, as the blue slice through $f$ shows at lower right. Unzipping one side of this digon and capping the resulting circle leaves the matching arc from $a$ to $a'$. [Drawing](../../Hexagonal_webs.pdf#page=11)

For the reduced web $R$, erase the boundaries of the selected faces and join the gray pairs. For the foam $h:U\to R$, unzip the crossed web edges as in [Figure 9](#fig:background-zip), read backwards. These unzips are disjoint. A face with two gray ends gives a digon to remove, and a face with none gives a circle to cap. In Robert's general construction four gray ends give a square, resolved according to the pairing. Reflect the foam to get $i:R\to U$, cf. ([Rob15](../paper.md#ref-Rob15), Definitions 3.12–3.13). When normalizing the pairing, we keep $i$ fixed and change the sign of $h$ if necessary. The following is ([Rob15](../paper.md#ref-Rob15), Definitions 3.3 and 4.9).

<a name="def:red-fitting"></a>

**Definition 2C.2.** Give the red edges arrows. The level of a selected $2k$-gon $f$ is $\operatorname{lev}(f)=2-k+\operatorname{outdeg}(f)$, where $\operatorname{outdeg}(f)$ counts the arrows leaving the red vertex in $f$. The total level is the sum over the selected faces. An orientation is fitting if all levels are nonnegative. A graph admitting one is admissible. An admissible graph is exact if its total level is zero, and minimal if no proper nonempty subset of its vertices induces an admissible graph.

Each red edge contributes once to the total outdegree. Hence the total level is independent of the arrows. In an exact graph every fitting orientation has level zero at every face. A hexagon needs one outgoing arrow, an octagon two. See [Figure 13](#fig:red-fit).

<a name="fig:red-fit"></a>

**Figure 13.** Every petal on the left sends out one arrow. Reversing the top edge gives levels $+1$ and $-1$. Only the two cyclic orientations fit. The cycle is minimal. Any proper nonempty subset induces a forest, with too few edges to supply one outgoing arrow per hexagon. [Drawing](../../Hexagonal_webs.pdf#page=12)

<a name="prop:red-count"></a>

**Lemma 2C.3.** For an exact paired red graph in a non-elliptic web $U$, $i$ and $h$ have degree zero and

<a name="eq:robert"></a>

$$
\tag{2C.4} h i=\pm\#\{\text{fitting orientations of }G\}\,\operatorname{id}_R .
$$

<a name="proof-prop:red-count"></a>

*Proof.*

Resolve each red edge in the composite $R\xrightarrow{i}U\xrightarrow{h}R$. The two choices give the two directions of that edge. A nonfitting term vanishes, and each fitting term gives the identity cylinder on $R$ with the same overall sign ([Rob15](../paper.md#ref-Rob15), Lemmas 3.20–3.23). Freeness in [Lemma 2B.1](#lem:mixed-hom) carries Robert's calculation from $\mathbb Q$ to $\mathbb Z$, also inside a larger web. □

If $h i=c\,\operatorname{id}_R$ and $c$ is invertible, then $ih/c$ projects $U$ onto $R$.

<a name="sub:integral-pairing"></a> <a name="section-2D"></a>

### 2D. The integral pairing

Close the flower with its six arcs to find the ranks of the mixed Hom groups. See [Figure 14](#fig:flower-prism).

<a name="fig:flower-prism"></a>

**Figure 14.** Closing the flower with its matching puts one digon on each side of the outer hexagon. The red arcs of $\overline W R$ belong to the matching. The undotted foam removes all six digons, leaving the hexagonal prism $P_6$. On the enlarged rim edge the two digon vertices trace the arched seam. Each digon contributes $[2]$ to the bracket. [Drawing](../../Hexagonal_webs.pdf#page=12)

<a name="proof-thm:flower-pairing"></a>

*Proof of [Lemma 2A.1](#thm:flower-pairing).*

Apply [Lemma 2C.3](#prop:red-count) to the six petals. The two orientations in [Figure 1](../paper.md#fig:flower) give $h i=\pm2\,\operatorname{id}_R$.

It remains to find the integral generators. By [Figure 14](#fig:flower-prism), $\langle \overline W R\rangle=[2]^6\langle P_6\rangle$, where $P_j$ denotes the closed prism on $j$ rungs. Resolve a side square. One term removes two rungs. The other has doubled end rungs and reduces by $j-2$ digon removals. Thus

[Square resolution](../../paper/figures/prism-square-resolution.pdf)

$$
\begin{gathered} \langle P_2\rangle=[2]^2[3],\qquad \langle P_j\rangle=\langle P_{j-2}\rangle+[2]^{j-2}[3]\quad(j\ge4\text{ even}). \end{gathered}
$$

The mixed bracket $[2]^6[3]([2]^4+2[2]^2)$ is monic of degree twelve. By [Lemma 2B.1](#lem:mixed-hom), each degree-zero mixed group is a copy of $\mathbb Z$. The double of $R$ is six circles, so $\operatorname{End}^0(R)=\mathbb Z\,\operatorname{id}_R$. The subgroups generated by $h$ and $i$ have the same index $d$ in their respective Hom groups, by reflection. Hence $d^2\mid2$ and $d=1$.

Over a field the rank of this pairing counts unshifted copies of $R$. A shifted copy would require a negative-degree mixed map. □

Over $\mathbb Q$ this gives Khovanov and Kuperberg's smallest noncanonical web, with decomposition $W=(W-R)+R$, see ([KK99](../paper.md#ref-KK99), Theorem 4).
