[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=56)

<a name="app:foam-relations"></a> <a name="section-D"></a>

## Appendix D. Relation cheat sheet

Read foams from bottom to top. A black dot on a facet acts by $X$ and has degree two. We use Khovanov's integral relations ([Kho04](../paper.md#ref-Kho04), §3), with the sphere and seam signs of ([MV07](../paper.md#ref-MV07), §2). Over $\mathbb{Z}[a,b,c]$ the dot polynomial is $P(X)=X^3-aX^2-bX-c$. Setting $a=b=c=0$ gives the ordinary relations.

*Dots and spheres.* Three dots on one facet give $X^3=0$ in the ordinary theory. In the universal theory replace $X^3$ by $aX^2+bX+c$. In both, the sphere trace is $\epsilon(1)=\epsilon(X)=0$ and $\epsilon(X^2)=-1$. [Drawing](../../Hexagonal_webs.pdf#page=56) · [TeX](../../paper/main.tex#L5136)

*Neck cutting.* Cut the tube along the dashed circle and cap both rims. Write $C_{ij}$ for $i$ dots on the upper cap and $j$ on the lower. In the ordinary theory,

$$
\text{tube}=-C_{20}-C_{11}-C_{02}.
$$

[Drawing](../../Hexagonal_webs.pdf#page=56) · [TeX](../../paper/main.tex#L5146)

Over $\mathbb{Z}[a,b,c]$ add $a(C_{10}+C_{01})+bC_{00}$ to the right-hand side.

*The theta foam.* Three disks meet along the oriented red circle. The entries $(r,s,t)$ count dots on the upper, lower and middle disks, respectively. First reduce each count to at most two by the dot relation.

$$
\theta(r,s,t)=\begin{cases}
+1 &(r,s,t)\text{ is a cyclic permutation of }(1,2,0),\\
-1 &(r,s,t)\text{ is a cyclic permutation of }(2,1,0),\\
0 &\text{otherwise.}
\end{cases}
$$

Reversing the seam reverses the sign. [Drawing](../../Hexagonal_webs.pdf#page=56) · [TeX](../../paper/main.tex#L5163)

*Dot migration at a seam.* In a transverse slice, let $X_i$ place a dot on facet $i$. The three elementary symmetric polynomials in these commuting operators act as follows.

$$
\begin{aligned}
X_1+X_2+X_3&=a,\\
X_1X_2+X_2X_3+X_3X_1&=-b,\\
X_1X_2X_3&=c.
\end{aligned}
$$

[Drawing](../../Hexagonal_webs.pdf#page=56) · [TeX](../../paper/main.tex#L5184)

*The colored zip and circle.* When $P$ splits with invertible root differences, the projector onto color $x$ is $e_x=\prod_{y\ne x}(X-y)/(x-y)$. Distinct colors $x,y$ at a zip force the third root on the seam's remaining facet. The zip followed by its reflection acts by $\pm(x-y)$ on these colors, as in [Figure 19](../paper.md#fig:local-colors). Closing a cup decorated by $e_x$ with a cap gives $\epsilon(e_x)=-1/P'(x)$. [Drawing](../../Hexagonal_webs.pdf#page=57) · [TeX](../../paper/main.tex#L5205)

*Circle, digon and square removal.* The foams give the following graded direct sums ([MV07](../paper.md#ref-MV07), Lemma 2.9). Here $[k]U$ means one copy of $U$ in each shift $k-1,k-3,\ldots,1-k$. Taking graded ranks recovers [Figure 7](../paper.md#fig:background-web).

$$
\text{circle}\cong[3]\,\varnothing,\qquad \text{digon}\cong[2]\,\text{strand},\qquad \text{square}\cong\text{horizontal smoothing}\oplus\text{vertical smoothing}.
$$

[Drawing](../../Hexagonal_webs.pdf#page=57) · [TeX](../../paper/main.tex#L5221)

Here $a=b=c=0$. In Robert's notation a decorated planar web represents the foam obtained by stacking $R\xrightarrow{i}U\xrightarrow{h}R$ with the indicated dots. Here $R$ is the matching, $h$ the reduction foam and $i$ its reflection. A red vertex selects a face, a black dot marks a facet, and dashed arcs pair gray ends. Once all red vertices have been removed, the remaining web stands for its identity foam. The local identities below are ([Rob15](../paper.md#ref-Rob15), Proposition 3.16).

*Resolve a crossed edge (the E-relation).* Unzip the crossed edge. The two terms place one dot on opposite sides of the smoothing. Direct the red edge toward the face receiving the dot. Its coefficient is $+1$ if the dotted side runs counterclockwise around that face and $-1$ if it runs clockwise ([Rob15](../paper.md#ref-Rob15), Figures 16–17 and Lemma 3.20). [Drawing](../../Hexagonal_webs.pdf#page=57) · [TeX](../../paper/main.tex#L5317)

*Erase an isolated red vertex.* With zero gray ends use the sphere trace above. With two gray ends the following entries multiply the identity on the single remaining strand. The top edge of the pictured digon runs counterclockwise around its interior.

| No dots | Top dot | Bottom dot | Both dots |
| --- | --- | --- | --- |
| $0$ | $+1$ | $-1$ | $0$ |

[Drawing](../../Hexagonal_webs.pdf#page=57) · [TeX](../../paper/main.tex#L5345)

With four gray ends, an undotted square gives minus the identity on its chosen smoothing. The dashed arcs specify which ends to join. [Drawing](../../Hexagonal_webs.pdf#page=57) · [TeX](../../paper/main.tex#L5360)

*Which terms survive?* At a selected $2k$-gon $f$ let $d$ be its red degree and $g=2k-2d$ its number of gray ends. Each incoming arrow supplies one dot. Using the level from [Definition 2C.2](../paper.md#def:red-fitting), the number of dots is

$$
d-\operatorname{outdeg}(f)=2-g/2-\operatorname{lev}(f).
$$

In an exact graph the levels sum to zero. A nonfitting orientation therefore has a face of positive level. There it gives a sphere with fewer than two dots or an undotted digon, and that term vanishes. A fitting orientation has level zero throughout, giving exactly two dots on a sphere, one on a digon and none on a square.

*Why the signs agree.* Group each edge sign with the face receiving its dot. At a digon the two ways to contribute are $(+1)(+1)$ and $(-1)(-1)$. On a sphere the two dots lie on the same oriented circle, so their edge signs multiply to $+1$ and the sphere trace contributes $-1$. A square contributes $-1$ for either pairing. The resulting sign is independent of the fitting orientation ([Rob15](../paper.md#ref-Rob15), Lemmas 3.21–3.23).

*One and two flowers.* For one flower all six petals give digons. A fitting orientation puts one dot on each, so one arrow forces the other five around the ring. Each of the two cycles contributes $+\operatorname{id}_R$ in the pictured convention. This gives $h i=2\,\operatorname{id}_R$ in [Figure 13](../paper.md#fig:red-fit), up to the choice of signs for the generators.

For two flowers, contract the bivalent paths as in [Figure 15](../paper.md#fig:theta). The octagon $A$ needs two outgoing routes, and the hexagon $B$ needs one. Any of the three routes can run from $B$ to $A$, and the other two are then forced. At $B$ the two incoming dots evaluate on a sphere. All other selected faces give one-dot digons. Thus the three terms have the same sign and the pairing has absolute value three. [Drawing](../../Hexagonal_webs.pdf#page=58) · [TeX](../../paper/main.tex#L5402)

To identify this count with the full integral pairing, one also needs the reduction and its reflection to generate the two mixed Hom groups. The colored zip and circle above supply the local units in the proof of [Lemma 3D.1](../paper.md#lem:pigments).
