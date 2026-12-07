[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=31)

<a name="sec:finite"></a> <a name="section-6"></a>

## 6. From flowers to large mu-coefficients

Next, the finite $\mu$-coefficients. In this section $v$ is the web grading variable, and $q$ is the variable in the ordinary KL polynomials.

<a name="section-6A"></a>

### 6A. A strip with a flower at its end

Start with the flower of ([G+26c](../paper.md#ref-G26b), §9B). Fork the negative legs and insert the repeated block at the three-strand cut, keeping the flower as in [Figure 34](#fig:strip).

<a name="fig:strip"></a>

**Figure 34.** The strips for $k=0,1$. The pink hexagons are the flower centers. One middle block adds a flower and a connector (ochre). The small $1$ marks the first leg. Read the boundary word counterclockwise from this leg. [Drawing](../../Hexagonal_webs.pdf#page=31)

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

**Figure 35.** Start at $*$ and follow one curved arrow for each middle block read as $(\mathrm{ABC})^3$. Multiply its weights. The downward arrow gives the terminal word carrying this coefficient in degree one. [Drawing](../../Hexagonal_webs.pdf#page=32)

<a name="proof-thm:strip"></a>

*Proof of [Theorem 1E.2](../paper.md#thm:strip).*

We first correct the raw web to the dual canonical vector $b_{c_k}$. We keep the middle-block transfer matrix $T$, the tail column $\rho$ and the change of cut basis $G$ from ([G+26c](../paper.md#ref-G26b), §§6–8). In the new basis, the product is $(pG^{-1})(GTG^{-1})^k(G\rho)$, with $p$ the prefix row. Let $\tau$ be the tripod and $\eta$ its merge, with $\tau^4$ denoting four side-by-side tripods. The new prefix is $p=(P,-\tau^4)$, where $P$ is the web in [Figure 36](#fig:finite-prefix-web). Its string of operators is

$$
Y_1Y_2H_2H_1Y_0Y_4H_3Y_2Y_4H_3H_2Y_1Y_3H_2H_1Y_0 .
$$

Here $Y$ is a split and $H$ is the elementary H-web of ([G+26c](../paper.md#ref-G26b), §3C). Read right to left, numbering positions from zero.

<a name="fig:finite-prefix-web"></a>

**Figure 36.** The prefix $P$ has three inputs below and twelve outputs above. For input $\mathrm{AAA}$ the labels above give its unique degree-zero output $S$. Four petals already meet the central hexagon. The join adds the other two. [Drawing](../../Hexagonal_webs.pdf#page=32)

In the new basis the prefix is

$$
pG^{-1}=\big((P-v\tau^4\eta)\Delta^{-1},\ \tau^4\big).
$$

Only the columns $\mathrm{ABC},\mathrm{ACB},\mathrm{BAC}$ of $P$ have negative degrees. The sole term below degree $-1$ is $v^{-2}\omega$ in the $\mathrm{ABC}$ column. The subtraction cancels it. The diagonal map $\Delta^{-1}$ multiplies these three columns by $v$ and fixes the others, so the prefix has polynomial entries. At input $\mathrm{AAA}$ its only constant output is $S$, with coefficient one (see [Appendix A](../paper.md#app:prefix)). The corrected middle and tail have polynomial entries, and their constant terms extend the leading prefix $S$ to $SM^kE$ ([G+26c](../paper.md#ref-G26b), §§6–8). Thus the product has $c_k$ with coefficient one modulo $v$ and every other coordinate in $v\mathbb Z[v]$. The product is bar-invariant, so it is $b_{c_k}$.

We now keep the exterior word $\omega$ at the prefix. On the six permutations of $\mathrm{ABC}$ in lexicographic order, the row of $P$ is

$$
(v^{-2}+5+3v^2,\ v^{-1}+4v+v^3,\ v^{-1}+4v+v^3,\ 1+v^2,\ 1+v^2,\ v).
$$

After correction the only constant entry is $1$ in the scalar state $*$. A middle block read as $(\mathrm{ABC})^3$ uses just the two states $(\mathrm{ABC},*)$, with constant transfer $K=\begin{pmatrix}0&1\\2&0\end{pmatrix}$. Both terminal words have zero constant column. Their linear columns are $(1,0)^{\mathsf T}$ for $\mathrm{ABCABC}$ and $(0,1)^{\mathsf T}$ for $\mathrm{AABBCC}$. For the second, apply the $Y$-tables to $\mathrm{ABC}$ in the tail $v^2\tau^2+vW_{\mathrm{AABBCC}}$, where $W_{\mathrm{AABBCC}}$ is the tail web with leading tensor word $\mathrm{AABBCC}$ ([G+26c](../paper.md#ref-G26b), §§6–8). Thus the two linear coefficients are the entries of $(0,1)K^k$, as in [Figure 35](#fig:strip-states). Since $K^2=2I$, this gives the two cases.

It remains to identify the linear coefficients with ordinary $\mu$. The length gaps are $17k+24$ and $17k+21$. For a word $a$ of content $(N,N,N)$ we have $\ell(\pi(a))=3N^2-\operatorname{inv}(a)$, counting inversions in the order $\mathrm{A}<\mathrm{B}<\mathrm{C}$. Here $\operatorname{inv}(c_k)=21+46k+27\binom{k}{2}$ and $\operatorname{inv}(a_k)=3\binom{6+3k}{2}$. Changing the tail removes three inversions. Write $x=\pi(a)$, $y=\pi(c_k)$ and $d=\ell(y)-\ell(x)$. With FKK’s quantum parameter $z=-v^{-1}$, the coefficient of the tensor word $a$ in $b_{c_k}$ is $v^dP^{J,+}_{x,y}(v^{-2})$, where $P^{J,+}$ is the alternating parabolic KL polynomial for $W_J=S_N^3$ ([F+98](../paper.md#ref-FKK98), Theorem $2.5'$), ([G+26c](../paper.md#ref-G26b), (4A.3)). For an odd gap $d$, the other terms in Deodhar’s alternating formula ([F+98](../paper.md#ref-FKK98), Theorem 1.3(2), equation (1.6)) have the form $\pm P_{xu,y}$, with $u\ne e$ in the parabolic. Minimality gives $\ell(xu)=\ell(x)+\ell(u)$, and $xu\ne y$ since the cosets differ. Thus any such term has degree strictly below $(d-1)/2$. Only $P_{x,y}$ contributes to the top allowed degree. For an even gap the linear term vanishes by parity. This completes the proof of [Theorem 1E.2](../paper.md#thm:strip).

<a name="rem:strip"></a>

**Remark 6B.1.** The same number occurs before correcting the web. Number its flowers $0,\ldots,k$. Neighboring rings have one dual edge between them. Select the rings $k,k-2,\ldots$ of positive index. These are disjoint and nonadjacent, with a unique pairing and two orientations per cycle. Their exact red graph gives $\pm2^{\lceil k/2\rceil}$ by [(2C.4)](../paper.md#eq:robert). A direct identification with the tensor coefficient is open.

For $k=0$ the raw coordinate at $a_0$ is $1+7v^2+11v^4+2v^6$. The matching summand supplies its constant term (see [Lemma 2A.1](../paper.md#thm:flower-pairing)). The other terminal word $a'_0$ has linear coefficient one after correction.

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

Fork the negative legs of the all-top chain in [Section 3](../paper.md#sec:chains), obtaining $W_n^+,R_n^+$ on $3k$ positive ends, where $k=3n+3$. Before forking, take the leftmost leg (the lower one in a tie) to be positive. Start just before that leg and read clockwise. Let $c_n^+$ be the leading tensor word of $W_n^+$ and put $y_n^+=\pi(c_n^+)$. For $J=S_k\times S_k\times S_k$, write $(S_{3k})^J$ for the minimum-length representatives of the cosets $xJ$.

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

By [Lemma 3E.1](../paper.md#thm:chain-order), $W_n-R_n$ is the class of one self-dual indecomposable in characteristic zero. Each fork multiplies its normalized double by $1+v^2$, by digon removal. The forked complement still has scalar degree-zero endomorphisms and none in negative degrees. Hence $B_n^+=W_n^+-R_n^+$ is the dual canonical vector with leading word $c_n^+$.

Write $u_a$ for the standard tensor coordinate of $B_n^+$ at $a$. We compare two counts. First, the dot product of the standard coordinates of webs $f,g$ on $b$ output legs is $v^b\langle \overline f g\rangle$, extended bilinearly, with the bracket in $v$ as in [Lemma 2B.1](../paper.md#lem:mixed-hom). Indeed, transposing a split gives $v$ times the reflected merge ([G+26c](../paper.md#ref-G26b), §3C). For a cup the factor is $v^2$ since the cup and cap entries on $\mathrm{AC},\mathrm{BB},\mathrm{CA}$ are $(1,v,v^2)$ and $(v^{-2},v^{-1},1)$. Reversing a generator inverts the factor, so the total power of $v$ is the increase in boundary size.

Now $u_{c_n^+}=1$ and all other $u_a$ lie in $v\mathbb Z[v]$. Thus the coefficient of $v^2$ in the normalized double is $\sum_{a\ne c_n^+}([v]u_a)^2$. For each balanced word $a\ne c_n^+$, $[v]u_a=\mu(\pi(a),y_n^+)$ by the parabolic calculation in [Section 6B](#sub:strip-transfer). [Section CB](../paper.md#app:second-coefficient) evaluates this sum of squares, and [Section CC](../paper.md#app:row-count) sums the linear terms by adding one cell at a time. Both give $169\cdot3^{n-2}+9n-2$ for $n\ge2$ and $66$ for $n=1$. Each $[v]u_a$ is a nonnegative integer, so equality forces every one to be zero or one.
