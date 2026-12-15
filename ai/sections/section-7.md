[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=44)

<a name="sec:annular"></a> <a name="section-7"></a>

## 7. From flowers to large group cohomology

Finally, let us put everything on an annulus. The web gives us an affine permutation, and counting tableaux bounds its coefficients.

<a name="sub:annular-reading"></a> <a name="section-7A"></a>

### 7A. Reading the annular webs

[Figure 37](#fig:annular) shows the annular symmetric webs for three near-Steinberg examples ([SX10](../paper.md#ref-SX10), [Lüb20](../paper.md#ref-Lue20), [G+26a](../paper.md#ref-G26a)). Start at the bottom with a single strand of thickness $N=2m+1$, the size of the affine permutation window. Read the gray strands upwards and follow the arrows on the blue zigzags. Thickness splits at a fork and adds at a merge. A strand leaving at one dashed edge continues at the same height on the other. See [Figure 38](#fig:annular-key) for the drawing conventions. [Figure 39](#fig:annular-first-sweep) follows the first sweep for $m=4$.

<a name="fig:annular"></a>

**Figure 37.** The cut-open webs for $m=4,5,6$. Filled red dots mark flower centers. At open dots the petals meet again around the annulus. Red numbers give face sizes ([Appendix B](../paper.md#app:faces)). [Drawing](../../Hexagonal_webs.pdf#page=45)

<a name="fig:annular-key"></a>

**Figure 38.** Number the spokes clockwise modulo $2m-1$. From the hole out, add one unit at $r$ on the inner circles and at $-r$ on the outer circles for $r=m-1,\ldots,1$. The arc ends at $-1$ ($-2$ for odd $m$). [Drawing](../../Hexagonal_webs.pdf#page=45)

<a name="fig:annular-first-sweep"></a>

**Figure 39.** The first forward sweep for $m=4$, on the annulus and cut open. The gold strand leaves the strip on the right and returns on the left, where $4+4=8$. [Drawing](../../Hexagonal_webs.pdf#page=45)

For $m\ge2$ write $\tilde S_N$ for the affine symmetric group and $W_f=S_N$ for its finite subgroup, with longest element $w_0$. Put $\rho=(m,m-1,\ldots,-m)$, $\theta=e_1-e_N$ and $\lambda=\rho-\theta$, where the $e_i$ are the standard coordinate vectors, $\rho$ is the Weyl vector and $\theta$ is the highest root. We write the affine window of $w$ as $[w(1),\ldots,w(N)]$, with $w(i+N)=w(i)+N$, and write $t_\nu$ for translation by the sum-zero integer vector $\nu$, with window entries $t_\nu(i)=i+N\nu_i$ for $1\le i\le N$. The web determines an affine permutation $C_m=u_mw_0$ as follows. Take

$$
z=(m-1,\,-m+1,-m+2,\ldots,m-1,\,-m+1),
$$

interchanging the last two entries when $m$ is odd. We read these windings from the three stages in [Appendix B](../paper.md#app:faces), with $z_i$ indexed by residue $i$ before sorting the window. The numbers $i-Nz_i$, $1\le i\le N$, give the window of $u_m$ in increasing order and that of $C_m$ in decreasing order. In particular, $C_m$ is longest in $C_m W_f$.

To locate $C_m$ in a double coset, start with the translation $t_\rho$. Its descending window has entries $i+N(m+1-i)$. Left multiplication by the affine simple reflection $s_0$ moves the two extreme residues across the cut. This lowers the highest winding by one and raises the lowest by one, giving the windings of $\lambda$. For odd $m$ also multiply on the left by $s_{N-1}$. The resulting window is that of $C_m$, so $C_m\in W_f t_\lambda W_f$.

For $C\in W_f t_\lambda W_f$ longest in $C W_f$, set

$$
h_C(v)=v^{\ell(C)-\ell(w_0)}P_{w_0,C}(v^{-2}),\qquad a=\binom N2=m(2m+1),\qquad d_*=m(m-1)+(m-2)^2.
$$

The top possible KL coefficient is $[v]h_C$ when the length gap is odd. The number $a$ counts the positive roots in type $A_{N-1}$, and $d_*$ is the largest charge in the tableau construction of [(7C.2)](#eq:charge-product). Each increase of two in the $v$-degree lowers the KL degree by one. We bound these coefficients by counting tableaux.

<a name="cor:affine"></a>

**Lemma 7A.1.** Fix $m\ge2$. For all sufficiently large primes $p$, the group $G=\operatorname{PSL}_{2m+1}(\mathbb F_p)$ has a faithful absolutely irreducible $\mathbb F_pG$-module $V_{m,p}$ that satisfies each of the three bounds in [Theorem 1E.3](../paper.md#thm:affine) for $C=C_m$, with $\dim_{\mathbb F_p} H^d(G,V_{m,p})$ in place of $[v^d]h_{C_m}(v)$ and the same degree ranges. In each bound the degree can be chosen before $p$.

For $m\ge4$ the number of interior hexagons grows quadratically. There are $f_6(m)=2m^2-m-7-2\varepsilon$ hexagons, three pentagons and $2+\varepsilon$ heptagons, where $\varepsilon=m\bmod 2$ (see [Appendix B](../paper.md#app:faces)). Thus the first estimate of [Theorem 1E.3](../paper.md#thm:affine) gives a coefficient at least $2^{f_6(m)/4-O(m\log m)}$ within $O(m^2)$ degrees of the degree-one coefficient. The full length gap has order $N^3$.

<a name="sub:averaging"></a> <a name="sec:averaging"></a> <a name="section-7B"></a>

### 7B. From spherical to ordinary coefficients

Let $n_\lambda$ be the longest element of $W_f t_\lambda W_f$. The spherical formula ([NR03](../paper.md#ref-NR03), Theorem 3.17(d)) reads $h_{n_\lambda}(v)=K_{\lambda,0}(v^2)$, where $K_{\lambda,0}(t)$ is the weight-zero Kostka–Foulkes polynomial. The substitution $t=v^2$ doubles degrees. The following lemma accounts for the remaining shift.

<a name="lem:affine-averaging"></a>

**Lemma 7B.1.** If $[t^j]K_{\lambda,0}(t)=A>0$, each $C$ in [Theorem 1E.3](../paper.md#thm:affine) satisfies $[v^d]h_C(v)\ge A/N!$ for some $1\le d\le 2j+a$.

<a name="proof-lem:affine-averaging"></a>

*Proof.*

Consider $\underline H_{w_0}\underline H_C$. Left multiplication by a finite simple reflection preserves the lower Bruhat ideal of $n_\lambda$, so the product is supported there. Write $n_\lambda=xCy$ with $x,y\in W_f$. Since $Cy\le C$, the standard term at $Cy$ occurs in $\underline H_C$ at $v=1$, and multiplying by $x$ gives $n_\lambda$. All terms are positive at $1$. Thus the coefficient $c(v)$ of $\underline H_{n_\lambda}$ in the KL basis is nonzero. It is bar-invariant with nonnegative coefficients ([EW14](../paper.md#ref-EW14)).

The coefficient of the standard basis element $H_{w_0}$ in $\underline H_C$ is $h_C(v)$. Project $\underline H_C$ onto the standard basis elements indexed by $W_f$. Its finite right descents force this projection to be $h_C\underline H_{w_0}$. Left multiplication by $\underline H_{w_0}$ preserves the span of each coset $W_f y$. Comparing the standard $w_0$-coordinates gives

$$
p_f(v)h_C(v) \ge_{\rm coeff} c(v)h_{n_\lambda}(v),
$$

where $\ge_{\rm coeff}$ means coefficientwise and $p_f$ is the symmetric Poincar\'e polynomial of $W_f$, with $\underline H_{w_0}^2=p_f(v)\underline H_{w_0}$. Choose an exponent $b\le0$ in $c(v)$. In degree $2j+b$ the right-hand side is at least $A$. As $p_f(1)=N!$ and its support lies in $[-a,a]$, some coefficient of $h_C$ in degree at most $2j+a$ is at least $A/N!$. Finally $w_0<C$, so $h_C\in v\mathbb Z[v]$. □

<a name="sec:charge"></a> <a name="section-7C"></a>

### 7C. Counting low-charge tableaux

Put $c=m-1$ and shift $\lambda$ by $(c^N)=(c,\ldots,c)$. Then $K_{\lambda,0}(t)$ counts semistandard tableaux of this shape with $m-1$ copies of each letter, weighted by charge ([NR03](../paper.md#ref-NR03), Theorem 4.12). We construct some of them by choosing the shapes of the subtableaux on $1,\ldots,i$. These shapes are the rows of a Gelfand–Tsetlin pattern. Entry $(i,j)$ counts the boxes in tableau row $j$ with entries at most $i$. In the charge scan, a wrap from $i$ to $i+1$ means restarting at the right end of the reading word to find the next $i+1$. It contributes $N-i$ to the charge. See [Figure 40](#fig:charge-roundings).

<a name="fig:charge-roundings"></a>

**Figure 40.** The first free choice for $m=4$. The two blue entries interlace with the same neighbors. The right-hand choice forces a wrap from $6$ to $7$, of charge $9-6=3$. [Drawing](../../Hexagonal_webs.pdf#page=47)

Start row $i$ with entries $B_{ij}=(N+i)/2-j-1$, $1\le j\le i$. For $i\ge2$, subtract one from the first entry and add one to the last. This fixes the odd rows. Take row two to be $(m-1,m-1)$. The entries in each remaining even row are half-integers. Group them in consecutive pairs and round one entry of each pair up and the other down. In the first and last pairs always round the left entry up. Each middle pair gives a choice, as in [Figure 40](#fig:charge-roundings). Every rounded entry interlaces with the adjacent odd rows. The row sums are $i(m-1)$ and the final row is the shifted $\lambda$. This gives $2^{(m-1)(m-2)/2}$ distinct tableaux.

<a name="statement-7C.1"></a>

**Lemma 7C.1.** The charge polynomial of these tableaux is

<a name="eq:charge-product"></a>

$$
\tag{7C.2} t^{m(m-1)}\prod_{s=3}^{m}\left(1+(2^{s-2}-1)t^{N-2s}\right)  \le_{\rm coeff} K_{\lambda,0}(t).
$$

<a name="proof-statement-7C.1"></a>

*Proof.*

Read the tableau from bottom to top and each row from left to right. In the right-to-left charge scan, matching $i$ to $i+1$ without wrapping requires the latter in a strictly lower row. Let $a_i(r)$ count the letters $i$ in the top $r$ rows. The number of wraps at this step is the maximum of zero and the deficits $a_{i+1}(r)-a_i(r-1)$. Indeed, these prefixes give all obstructions to a matching because the eligible sets are nested. The greedy rule attains the bound by taking the nearest eligible letter, or the rightmost remaining letter on a wrap.

Write $S_i(r)$ for the sum of the first $r$ entries of pattern row $i$, padding with zeros. For $r\le i$ the deficit is

$$
S_{i+1}(r)-S_i(r)-S_i(r-1)+S_{i-1}(r-1).
$$

For $r>i$ it vanishes. The base sum is $r(N+i-r-3)/2$, with endpoint correction $-1$ for $0<r<i$ and zero at the ends. Rounding adds $\epsilon_i(r)=\pm\tfrac12$ for even $i$ and odd $r$, and zero otherwise. In the deficit the base contributes $1/2$, the endpoint correction is nonpositive, and at most one rounding error survives. Each step therefore wraps at most once, contributing $N-i$ when it does.

Steps $i=1,2$ have no wrap. Every odd step $i\ge3$ wraps, as its deficit at $r=1$ is one. Together these steps contribute $m(m-1)$. For $i=2s$, the rounding term is $-\epsilon_i(u)$ at the odd member $u$ of $\{r-1,r\}$. A free pair beginning at $u$ has zero endpoint correction at $r=u$. Thus the step wraps precisely when some free pair rounds down first. Of the $2^{s-2}$ choices in row $2s$, exactly one avoids the wrap ($s\ge2$). The rows are independent, giving [(7C.2)](#eq:charge-product). □

<a name="statement-7C.3"></a>

**Example 7C.3.** For $m=4$ the product is $t^{12}(1+t^3)(1+3t)$. In degrees $12,13,15,16$ our construction gives $1,3,1,3$ tableaux, respectively. The corresponding coefficients of the full Kostka–Foulkes polynomial are $25$, $59$, $255$ and $469$.

Since each step wraps at most once, these tableaux have charge at most $a$. Some charge therefore occurs at least $2^{(m-1)(m-2)/2}/(a+1)$ times. More precisely the top charge in [(7C.2)](#eq:charge-product) is $d_*$ and its coefficient is $\prod_{j=1}^{m-2}(2^j-1)$. [Lemma 7B.1](#lem:affine-averaging) now gives the first bound in [Theorem 1E.3](../paper.md#thm:affine).

<a name="prop:charge-walks"></a>

**Lemma 7C.4.** For every $\delta>0$ there is a $K_\delta$ such that, for all sufficiently large $m$ and every $C$ in [Theorem 1E.3](../paper.md#thm:affine),

$$
\max_{1\le d\le K_\delta m^2}[v^d]h_C(v)\ge 2^{(1-\delta)m^2}.
$$

<a name="proof-prop:charge-walks"></a>

*Proof.*

Allow more roundings in each even row $2s\ge4$. Fix $h\ge1$, keep the endpoint pairs, and round the $2s-4$ middle entries according to a walk from $0$ to $0$ in $[-h,h]$, taking steps $+1$ for up and $-1$ for down. Its height is twice the cumulative rounding error. Interlacing is unchanged and the row sum is preserved. In a deficit the doubled errors at $r$ and $r-1$ have opposite parity, each of absolute value at most $h$. Thus the rounding contribution is at most $(2h-1)/2$. There are at most $h$ wraps per step and the charge is at most $ha$.

Let $T_h$ be the adjacency matrix of the path on $-h,\ldots,h$. The number of walks is $(T_h^{2s-4})_{00}$. Its top eigenvalue is $\gamma_h=2\cos(\pi/(2h+2))$, and the squared central coordinate of the normalized sine eigenvector is $1/(h+1)$. Since the power is even, the number of walks is at least $\gamma_h^{2s-4}/(h+1)$. Multiply over $3\le s\le m$, pigeonhole the charges, and apply [Lemma 7B.1](#lem:affine-averaging). This gives

$$
\max_{1\le d\le(2h+1)a}[v^d]h_C(v)  \ge \frac{\gamma_h^{(m-1)(m-2)}}{(h+1)^{m-2}(ha+1)N!}.
$$

Fix $h$ with $\log_2\gamma_h>1-\delta$ and let $m$ grow. □

<a name="section-7D"></a>

### 7D. The first spherical charges

How far above the first charge does exponential growth begin? Write $g_j=[t^j]K_{\lambda,0}(t)$. The positive coordinates of $\lambda$ form $\gamma=(m-1,m-1,m-2,\ldots,1)$, of size $k=m(m+1)/2-1$. The negative coordinates are their opposites in reverse order. Extend each row of $\gamma$ by $h$ boxes, as below. See [Figure 41](#fig:affine-band).

<a name="fig:affine-band"></a>

**Figure 41.** The staircase $\gamma$ (gray) and the band of new boxes for $m=4$, $h=2$. Boxes on one antidiagonal carry the same row-plus-column number and can be filled in any order. [Drawing](../../Hexagonal_webs.pdf#page=48)

<a name="prop:first-charges"></a>

**Lemma 7D.1.** The first nonzero term occurs in degree $k$, and $(g_k,g_{k+1},g_{k+2})=(1,m-1,(m-1)^2)$. For each integer $h\ge1$,

$$
\max_{k\le j\le k+hm} g_j\ge \frac{(m!)^{2h}}{m^2(hm)!\sum_{u=0}^{hm}\operatorname{part}(u)},
$$

where $\operatorname{part}(u)$ counts the partitions of $u$.

<a name="proof-prop:first-charges"></a>

*Proof.*

Write $V(\nu)$ for the irreducible $\operatorname{GL}_N$-module of highest weight $\nu$. Let $M_d$ be the multiplicity of $V(\lambda)$ in $\operatorname{Sym}^d(\mathfrak{gl}_N)$. By Kostant's harmonic decomposition ([LL20](../paper.md#ref-LL20), Proposition 2.1(1), equation (4)),

$$
\sum_{d\ge0}M_dt^d=K_{\lambda,0}(t)\prod_{i=1}^N(1-t^i)^{-1}.
$$

By Cauchy's formula, $M_d$ sums the multiplicities in $\operatorname{End}(V(\mu))$ for partitions $\mu$ of $d$ with at most $N$ parts. Here $\ell(\mu)$ counts the parts of $\mu$. Twisting by the $(m-1)$st power of the determinant identifies the summand with the Littlewood–Richardson coefficient $c_{\lambda+(c^N),\mu}^{\mu+(c^N)}$, where $c=m-1$. This forces $\gamma\subseteq\mu$, so $g_j=0$ for $j<k$.

If $\ell(\mu)\le m+1$, the skew shape $(\mu+(c^N))/(\lambda+(c^N))$ consists of $\mu/\gamma$ to the right of column $c$ and a rotated $\gamma$ below and to the left. The components share no rows or columns. Hence the multiplicity in $\operatorname{End}(V(\mu))$ is the coefficient of $s_\mu$ in their Schur product, with $s_\nu$ denoting the Schur function of the straight or skew shape $\nu$,

$$
[s_\mu]\bigl(s_{\mu/\gamma}s_\gamma\bigr) =\sum_\tau(c_{\gamma,\tau}^{\mu})^2.
$$

In degree $k$ only $\gamma$ contributes. In degree $k+1$ any of the $m$ addable boxes contributes one. In degree $k+2$ two distinct addable boxes contribute two, a horizontal domino in the first row contributes one, and a vertical domino in the equal first two rows contributes one. The remaining shape $(\gamma,1,1)$ contributes zero because the first $m$ coordinates of its highest weight $\mu-w_0\mu$ in $\operatorname{End}(V(\mu))$ sum to $k-1$, while those of $\lambda$ sum to $k$. Thus $(M_k,M_{k+1},M_{k+2})=(1,m,2\binom m2+2)$. Dividing by the invariant series, which starts $1+t+2t^2$, gives $(1,m-1,(m-1)^2)$ for the first three coefficients.

For the bound take $\mu=\gamma+(h^m)$. As in [Figure 41](#fig:affine-band), $\mu/\gamma$ has a first antidiagonal of size one, then $h-1$ of size $m$, then one of size $m-1$. Fill by increasing antidiagonal, in any order within each. This gives at least $(m!)^h/m$ standard tableaux. Write $f^\nu$ for the number of standard tableaux of a straight or skew shape. The skew character decomposition and Cauchy–Schwarz give

$$
f^{\mu/\gamma}=\sum_\tau c_{\gamma,\tau}^\mu f^\tau, \qquad (f^{\mu/\gamma})^2\le(hm)!\sum_\tau(c_{\gamma,\tau}^\mu)^2.
$$

Thus $M_{k+hm}\ge (m!)^{2h}/(m^2(hm)!)$. In the harmonic formula this multiplicity is a sum of $g_k,\ldots,g_{k+hm}$ with total weight at most $\sum_{u=0}^{hm}\operatorname{part}(u)$, as claimed. □

Fix $0<\epsilon<1/e$ and take $h=\lfloor\epsilon m\rfloor$. Stirling's formula and $\log\sum_{u=0}^{hm}\operatorname{part}(u)=O(\sqrt{hm}+\log(hm+1))$ give a coefficient at least $2^{(\epsilon\log_2(1/(e\epsilon))-o(1))m^2}$ within $\epsilon m^2$ charges of $k$. By [Lemma 7B.1](#lem:affine-averaging), the same exponential rate holds in each $h_C$ in some degree between $1$ and $2k+2\epsilon m^2+a$. The lower edge $k$ is specific to spherical charge. For any $\epsilon>0$, choosing $0<\epsilon'<\min(\epsilon,1/e)$ gives some $g_j\ge 2^{c_\epsilon m^2}$ with $k\le j\le k+\epsilon m^2$ for large $m$.

<a name="section-7E"></a>

### 7E. The mean charge

<a name="prop:mean-charge"></a>

**Lemma 7E.1.** The mean charge of a weight-zero tableau of shape $\lambda$ (after shifting) is of order $N^{5/2}$. Each $h_C$ in [Theorem 1E.3](../paper.md#thm:affine) has a coefficient at least $2^{a-O(N\log N)}$ in degree at most $2a\sqrt{N+1}+a$.

<a name="proof-prop:mean-charge"></a>

*Proof.*

Write $m_\eta=\dim V(\lambda)_\eta$ for the dimension of the weight-$\eta$ subspace in the highest-weight module $V(\lambda)$. In the Weyl dimension formula each root between two interior indices contributes a factor two. The other factors are at least one. There are at most $(N-2)^N$ weights, since their coordinates lie in $[-(m-1),m-1]$. The root operator moving one unit from a positive to a negative coordinate is injective on that weight space. Iterating shows that $m_0$ is maximal. Hence $m_0\ge 2^{\binom{N-2}{2}}/(N-2)^N$.

Let $J$ be the charge of a uniformly chosen weight-zero tableau. Fix a root $\alpha$. Of the $\mathfrak{sl}_2$-strings in direction $\alpha$ through weight zero, choose one uniformly, counting multiplicities. Write $K$ for its half-length. Then $q_j=\Pr(K\ge j)=m_{j\alpha}/m_0$ is independent of $\alpha$ by Weyl symmetry. The two means are related by

$$
\mathbb E[J]=K'_{\lambda,0}(1)/m_0 =\sum_{\alpha>0}\sum_{j\ge1}m_{j\alpha}/m_0=a\,\mathbb E[K].
$$

Indeed, differentiating $\prod_{\alpha>0}(1-te^{-\alpha})^{-1}$ at $1$ multiplies its value by $\sum_{\alpha>0}\sum_{j\ge1}e^{-j\alpha}$. Multiply by the Weyl numerator and take the constant term.

The Cartan part of the quadratic Casimir vanishes on the zero-weight space. For the raising and lowering operators $E_\alpha,F_\alpha$, the root contribution $E_\alpha F_\alpha+F_\alpha E_\alpha$ is $2K(K+1)$ at the middle of a string. Taking traces gives

$$
\mathbb E[K(K+1)]=\frac{(\lambda,\lambda+2\rho)}{2a} =\frac{N+1}{4}-\frac{4N-6}{N(N-1)}.
$$

Thus $\mathbb E[J]\le a\sqrt{N+1}/2$. At least half the tableaux have charge at most $a\sqrt{N+1}$. Dividing $m_0/2$ by the number of these possible charges and applying [Lemma 7B.1](#lem:affine-averaging) gives the claimed coefficient.

For the lower bound on the mean, the weights $j\alpha$ correspond to tableau contents $(m-1)^N+j(e_u-e_v)$ for $\alpha=e_u-e_v$. Thus the $q_j$ are log-concave by ([H+22](../paper.md#ref-HMMS22), Theorem 2). Since $q_0=1$, the decreasing successive ratios on the positive support give $q_{i+j}\le q_iq_j$. With $s=\mathbb E[K]$ this gives $\mathbb E[K(K-1)]/2=\sum_{i,j\ge1}q_{i+j}\le s^2$. The Casimir identity now gives $s\asymp\sqrt N$, as required. □

<a name="proof-thm:affine"></a>

*Proof of [Theorem 1E.3](../paper.md#thm:affine).*

The first bound, with $2d_*+a=6m^2-9m+8$, follows from [(7C.2)](#eq:charge-product) and [Lemma 7B.1](#lem:affine-averaging), the second from [Lemma 7C.4](#prop:charge-walks), and the third from [Lemma 7E.1](#prop:mean-charge) with $N=2m+1$. □

<a name="section-7F"></a>

### 7F. From the web to group cohomology

<a name="proof-cor:affine"></a>

*Proof of [Lemma 7A.1](#cor:affine).*

Choose $C=C_m=u_mw_0$, with $u_m$ the increasing-window representative, and let $d$ be any of the degrees supplied by [Theorem 1E.3](../paper.md#thm:affine). We choose $p$ after $d$. We will obtain $V_{m,p}$ from the simple module of highest weight $u_m^{-1}\cdot_p0$. Our shifted action at $p$ is $(t_\nu\sigma)\cdot_p\eta=\sigma(\eta+\rho)+p\nu-\rho$. Order the residues $i_j$ by decreasing $z_{i_j}$, breaking ties by increasing residue, using the windings from [Section 7A](#sub:annular-reading). For even and odd $m$ this gives, respectively,

$$
(1,N-1,N-2,\ldots,2,N),\qquad (1,N,N-2,N-3,\ldots,2,N-1).
$$

For $\sigma(j)=i_j$, the window gives $u_m=t_{-z}\sigma$. The shifted action then gives the coordinates $pz_{i_j}+j-i_j$ of $u_m^{-1}\cdot_p0$. For $p>N$ the successive differences lie in $[0,p-1]$, so the weight is $p$-restricted. It is regular and nonzero, and its coordinates sum to zero.

In the convention of ([G+26a](../paper.md#ref-G26a), §6B), the spherical formula and KL inversion give the following formula for the parabolic KL coefficient $m_{e,u_m^{-1}}(v)$, where $e$ is the identity.

$$
m_{e,u_m^{-1}}(v)=v^{\ell(u_m)}P_{w_0,w_0u_m^{-1}}(v^{-2}) =h_{C_m}(v).
$$

Here $\ell(C_m)=\ell(u_m)+\ell(w_0)$. Take $p$ large enough for the eventual character formula and $p>(4d+1)(N-1)$ for every chosen $d$. By ([Lüb20](../paper.md#ref-Lue20), Theorem 4.5) with $y=e$ and $x=u_m^{-1}$, $[v^d]h_{C_m}$ is the degree-$d$ cohomology dimension for the algebraic group with this simple highest-weight module. The finite group $\operatorname{SL}_N(\mathbb F_p)$ has the same cohomology with the restricted module by ([B+01](../paper.md#ref-BNP01), Theorem 7.5) with $s=d$, $r=1$, $u=u_m^{-1}$ and $\nu=0$. The weights in the comparison agree since $u\cdot_p\nu=u\cdot_p0+p\nu=u_m^{-1}\cdot_p0$. The module has an absolutely irreducible $\mathbb F_p$-form ([Lüb20](../paper.md#ref-Lue20), Proposition 5.3(a),(b)). Its root-lattice highest weight makes the center act trivially. Quotienting by the center preserves cohomology since its order is prime to $p$. The resulting nontrivial module for the simple group $\operatorname{PSL}_N(\mathbb F_p)$ is faithful. □

For $m=4$ set the parameter of the shifted action to $9$. Then the weight $u_4^{-1}\cdot_9 0$ is $(6,7,7,7,7,7,7,6)$ in fundamental weight coordinates. Scott and Sprowl use this weight at affine parameter $9$ and label it by $b$ with $b\cdot_9(-2\rho)=u_4^{-1}\cdot_9 0$ ([SS16](../paper.md#ref-SS16), §2). Since $-2\rho=w_0\cdot_9 0$ and $0$ is regular, $bw_0=u_4^{-1}$. Conjugating by $w_0$ changes their negative affine wall to our positive one and fixes the lower index $w_0$. Inverting the indices then gives $(w_0bw_0)^{-1}=u_4w_0=C_4$. Scott and Sprowl compute the coefficient modulo $2^{64}$, and ([Lüb20](../paper.md#ref-Lue20), Theorem 4.7) gives the exact value.

<a name="section-7G"></a>

### 7G. How good are the bounds?

Guralnick and Tiep ask how $\dim H^1$ can grow with rank and raise the question of higher cohomology ([GT11](../paper.md#ref-GT11), pp. 545–546). In defining characteristic the root system and $d$ bound $\dim H^d(G,V)$ uniformly over irreducible $V$ ([B+15](../paper.md#ref-BNPPSS15), Theorem 1.2.1), with an explicit rank bound for $d=1$ in ([PS14](../paper.md#ref-ParSte14), Theorem B). The degree $d$ in our argument can grow with $m$. How fast the near-Steinberg degree-one coefficient grows, or equivalently how fast $\dim H^1$ grows for this family in large characteristic ([And86](../paper.md#ref-And86), [B+01](../paper.md#ref-BNP01), [Lüb20](../paper.md#ref-Lue20)), remains open. However, the third bound in [Theorem 1E.3](../paper.md#thm:affine) has the best possible leading exponent uniformly over the double coset. At its longest element $n_\lambda$ the coefficients sum to $\dim V(\lambda)_0$ by the spherical formula ([NR03](../paper.md#ref-NR03), Theorem 3.17(d)), and Weyl's dimension formula bounds this by $2^{N(N-1)/2}$, with a factor of at most two per positive root.
