[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=39)

<a name="sec:finite"></a> <a name="section-6"></a>

## 6. From flowers to large mu-coefficients

We now change bases once more. In [Section 5](../paper.md#sec:honeycomb) we expanded a web in the dual canonical basis. Here we take one dual canonical vector and expand it in tensor words. We want the coefficient of $v$ in two of its coordinates. The two words differ only at the last six legs. In this section $v$ is the web grading variable, and $q$ is the variable in the ordinary KL polynomials.

<a name="section-6A"></a>

### 6A. A strip with a flower at its end

Start with the flower of ([G+26c](../paper.md#ref-G26b), §9B). Fork the negative legs and insert $k$ copies of the middle block at the three-strand cut, keeping the flower as in [Figure 34](#fig:strip).

<a name="fig:strip"></a>

**Figure 34.** The strips for $k=0,1$. The pink hexagons are the flower centers. One middle block adds a flower and a gray-green connector. The small $1$ marks the first leg. Read the boundary word counterclockwise from this leg. [Drawing](../../Hexagonal_webs.pdf#page=39)

The strip has leading tensor word $c_k=SM^kE$, where

$$
S=\mathtt{AABABBAACACC},\qquad M=\mathtt{BBBAACACC},\qquad E=\mathtt{BBCBCC}.
$$

The words $S,M,E$ are the start, middle and end blocks, respectively. Here is the second web of [Figure 34](#fig:strip). Start at the arrow and read counterclockwise. As in [Example 4A.1](../paper.md#ex:flag-braden), follow the boundary depths. A rise, no change and a drop give $\mathtt A,\mathtt B,\mathtt C$, respectively. For instance, $0,1,2,2$ gives the first three letters $\mathtt{AAB}$.

[Drawing in the TeX source](../../paper/main.tex#L3534)

From the starting sector we can cut off the twelve legs of $S$ along the sloping line, or the six legs of $E$ along the horizontal line. This leaves the nine legs of $M$ in between. Each cut crosses three strands and opens up two hexagons. The web block for $S$ contains five complete hexagons. Each $M$ contains six, and each join completes two more. In $S$ and each $M$, a central hexagon has four neighbors in the block and two at the outgoing join. The sixth face internal to $M$ is the connector. This accounts for $k+1$ flowers and $k$ connectors. Indeed Euler's formula with $25k+30$ trivalent vertices and $9k+18$ boundary vertices gives precisely $8k+7$ bounded faces. The six-cycles and their attachments can be read from `check_strip_faces.py`.

Recall that for $x<y$ of odd length gap $d=\ell(y)-\ell(x)$, we write $\mu(x,y)=[q^{(d-1)/2}]P_{x,y}(q)$. Set $\mu(x,y)=0$ in all other cases.

A word is balanced if the three letters occur equally often and dominant if each prefix has $\#\mathtt A\ge\#\mathtt B\ge\#\mathtt C$. A dominant word of content $(N,N,N)$, meaning $N$ copies of each letter, records the rows of a standard tableau. For any word of this content, $\pi$ lists the positions of the $\mathtt C$'s, then the $\mathtt B$'s, then the $\mathtt A$'s, increasingly within each block. These permutations are the minimum-length representatives of the cosets $x(S_N\times S_N\times S_N)$ in $S_{3N}$. Put $y_k=\pi(c_k)$ and $\omega=(\mathtt{ABC})^4$. We compare two lower words, which differ only at the last six letters. Namely,

$$
a_k=\omega(\mathtt{ABC})^{3k}\mathtt{ABCABC},\qquad a'_k=\omega(\mathtt{ABC})^{3k}\mathtt{AABBCC}.
$$

For $c_k,a_k,a'_k$ we have $N=6+3k$. Here are the two tails on their own. Renumber the six positions from $1$ to $6$. Put the positions of $\mathtt A,\mathtt B,\mathtt C$ in the first, second and third rows, respectively. Read the rows from the bottom up to get the dots.

[Drawing in the TeX source](../../paper/main.tex#L3628)

In the full permutation the positions from the common prefix come first in each of the three blocks. The pictures give the relative order of the six remaining entries.

<a name="sub:strip-transfer"></a> <a name="section-6B"></a>

### 6B. Reading the two coefficients

At the three-strand cut, the transfer uses the $27$ tensor words of length three and one scalar state, denoted by $*$. For the readout in [Figure 35](#fig:strip-states), the degree-one calculation uses just $(\mathtt{ABC},*)$ in that order. Each cut strand carries an $\mathtt A$, $\mathtt B$ or $\mathtt C$. The extra state $*$ carries a scalar, with no strands across the cut. We use the transfer twice. First we check the leading word. Then we prescribe the outside letters and look for the coefficient of $v$. Only the second calculation reduces to two states.

<a name="fig:strip-states"></a>

**Figure 35.** Start at $*$ and follow one curved arrow for each middle block read as $(\mathtt{ABC})^3$. Multiply its weights. The downward arrow gives the terminal word carrying this coefficient in degree one. [Drawing](../../Hexagonal_webs.pdf#page=40)

<a name="proof-thm:strip"></a>

*Proof of [Theorem 1E.2](../paper.md#thm:strip).*

We first correct the raw web to the dual canonical vector $b_{c_k}$. Why correct it? Already for $k=0$ the raw web has a constant term at $a_0$ as well as at $c_0$ (see [Remark 6B.1](#rem:strip)). Use the middle-block transfer matrix $T$, the tail column $\rho_{\rm tail}$ and the change of cut basis $G$ from ([G+26c](../paper.md#ref-G26b), §§6–8). Let $\tau$ be the tripod and $\eta$ its merge, with $\tau^4$ denoting four side-by-side tripods. In the original cut basis the prefix row is $\mathbf p=(P,-\tau^4)$, where $P$ is the web in [Figure 36](#fig:finite-prefix-web). In the new basis the product is $(\mathbf pG^{-1})(GTG^{-1})^k(G\rho_{\rm tail})$. The adjacent $G^{-1}G$ cancel at every cut. The point of inserting them is to get rid of negative powers of $v$ in the individual blocks. The string of operators for the prefix $P$ is

$$
Y_1Y_2H_2H_1Y_0Y_4H_3Y_2Y_4H_3H_2Y_1Y_3H_2H_1Y_0 .
$$

Here $Y$ is a split and $H$ is the elementary H-web of ([G+26c](../paper.md#ref-G26b), §3C). Read right to left, numbering positions from zero. Here are the first four steps on input $\mathtt{AAA}$. The shading picks out the piece we have just added.

[Drawing in the TeX source](../../paper/main.tex#L3709)

After splitting strand $0$ we have four strands. Put in a rung between $1$ and $2$, then one between $2$ and $3$. Now split strand $3$. In all, the nine splits take us from three strands to the twelve in [Figure 36](#fig:finite-prefix-web).

<a name="fig:finite-prefix-web"></a>

**Figure 36.** The prefix $P$ has three inputs below and twelve outputs above. For input $\mathtt{AAA}$ the labels above give its unique degree-zero output $S$. Four petals already meet the central hexagon. The join adds the other two. [Drawing](../../Hexagonal_webs.pdf#page=41)

The diagonal correction $\Delta^{-1}$ multiplies the $\mathtt{ABC},\mathtt{ACB},\mathtt{BAC}$ columns by $v$ and fixes the others. In the new basis the prefix is

$$
\mathbf pG^{-1}=\big((P-v\tau^4\eta)\Delta^{-1}, \tau^4\big).
$$

Only the columns $\mathtt{ABC},\mathtt{ACB},\mathtt{BAC}$ of $P$ have negative degrees. The sole term below degree $-1$ is $v^{-2}\omega$ in the $\mathtt{ABC}$ column. To see the subtraction, read the three bottom letters into the merge $\eta$. Above the dashed line each tripod contributes $\mathtt{ABC}$ with coefficient one. We give the coefficient of $\omega$ below each picture.

[Drawing in the TeX source](../../paper/main.tex#L3777)

On the left the merge contributes $v^{-3}$. Multiplying by $v$ gives exactly the $v^{-2}$ to be subtracted. On the right the scalar column still contributes $1$ at $\omega$. The diagonal correction then makes the prefix polynomial in $v$. At input $\mathtt{AAA}$ its only constant output is $S$, with coefficient one (see [Appendix A](../paper.md#app:prefix)). The corrected middle and tail have polynomial entries. Write $e_u$ for the standard tensor vector indexed by a word $u$. Then $(G\rho_{\rm tail})\big\vert_{v=0}=e_{\mathtt{AAA}}\otimes e_E$ and $\bigl((GTG^{-1})\big\vert_{v=0}\bigr)e_{\mathtt{AAA}}=e_{\mathtt{AAA}}\otimes e_M$ ([G+26c](../paper.md#ref-G26b), Lemmas 7D.1 and 7D.3). Thus for every $k$ only the $\mathtt{AAA}$ column reaches the prefix modulo $v$, giving $e_{SM^kE}$. In the original basis the web maps $P,-\tau^4$ commute with the tensor bar involution, which sends the scalar $v$ to $v^{-1}$, as do $T$ and $\rho_{\rm tail}$ ([G+26c](../paper.md#ref-G26b), proof of Lemma 7E.1). Hence the product is $b_{c_k}$. So the new basis lets us read off the leading word modulo $v$, while bar invariance is clear in the original basis. Together these characterize the dual canonical vector.

We now keep the exterior word $\omega$ at the prefix. On the six permutations of $\mathtt{ABC}$ in lexicographic order, the row of $P$ is

$$
(v^{-2}+5+3v^2, v^{-1}+4v+v^3, v^{-1}+4v+v^3, 1+v^2, 1+v^2, v).
$$

After correction the only constant entry is $1$ in the scalar state $*$. A middle block read as $(\mathtt{ABC})^3$ uses just the two states $(\mathtt{ABC},*)$, with constant transfer $K=\left(\begin{smallmatrix}0&1\\2&0\end{smallmatrix}\right)$. Both terminal words have zero constant column. Their linear columns are $(1,0)^{\mathsf T}$ for $\mathtt{ABCABC}$ and $(0,1)^{\mathsf T}$ for $\mathtt{AABBCC}$. For the second, apply the $Y$-tables to $\mathtt{ABC}$ in the tail $v^2\tau^2+vW_{\mathtt{AABBCC}}$, where $W_{\mathtt{AABBCC}}$ is the tail web with leading tensor word $\mathtt{AABBCC}$ ([G+26c](../paper.md#ref-G26b), §§6–8). Now the tail has to supply the $v$. Its constant term is zero, and we have already ruled out negative degrees. So we take the constant term everywhere else. For instance, with one middle block we start in $*$ and end in $\mathtt{ABC}$ with weight two. Only the tail $\mathtt{ABCABC}$ picks this up. Thus the two linear coefficients are the entries of $(0,1)K^k$, as in [Figure 35](#fig:strip-states). Since $K^2=2I_2$, this gives the two cases.

It remains to identify the linear coefficients with ordinary $\mu$. The length gaps from $\pi(a_k)$ and $\pi(a'_k)$ to $y_k$ are $17k+24$ and $17k+21$, respectively. For a word $a$ of content $(N,N,N)$ we have $\ell(\pi(a))=3N^2-\operatorname{inv}(a)$, counting inversions in the order $\mathtt A<\mathtt B<\mathtt C$. Here $\operatorname{inv}(c_k)=21+46k+27\binom{k}{2}$ and $\operatorname{inv}(a_k)=3\binom{6+3k}{2}$. Changing the tail removes three inversions. In $\mathtt{ABCABC}$ the first $\mathtt B$ passes the second $\mathtt A$ when we sort the word. The first $\mathtt C$ passes the second $\mathtt A$ and the second $\mathtt B$. Inversions with the prefix stay the same. Write $x=\pi(a)$, $y=\pi(c_k)$ and $d=\ell(y)-\ell(x)$. With FKK's quantum parameter $z=-v^{-1}$, the coefficient of the tensor word $a$ in $b_{c_k}$ is $v^dP^{J,+}_{x,y}(v^{-2})$, where $P^{J,+}$ is the alternating parabolic KL polynomial for $W_J=S_N^3$ ([F+98](../paper.md#ref-FKK98), Theorem $2.5'$), ([G+26c](../paper.md#ref-G26b), (4A.3)). A term $q^j$ thus appears at $v^{d-2j}$. In our one-block example the gap for $a_1$ is $41$, so the $2$ we just found at $v$ sits at $q^{20}$. Why does it survive the passage from the parabolic to the ordinary polynomial? For an odd gap $d$, the other terms in Deodhar's alternating formula ([F+98](../paper.md#ref-FKK98), Theorem 1.3(2), equation (1.6)) have the form $\pm P_{xu,y}$, with $u$ a nonidentity element of $W_J$. Minimality gives $\ell(xu)=\ell(x)+\ell(u)$, and $xu\ne y$ since the cosets differ. Thus any such term has degree strictly below $(d-1)/2$. Only $P_{x,y}$ contributes to the top allowed degree. For an even gap the linear term vanishes by parity. This completes the proof of [Theorem 1E.2](../paper.md#thm:strip). □

<a name="rem:strip"></a>

**Remark 6B.1.** The same number occurs before correcting the web. Number its flowers $0,\ldots,k$. Neighboring rings have one dual edge between them. Select the rings $k,k-2,\ldots$ of positive index. These are disjoint and nonadjacent, with a unique pairing and two orientations per cycle. Their exact red graph gives $\pm2^{\lceil k/2\rceil}$ by [(2C.4)](../paper.md#eq:robert). A direct identification with the tensor coefficient is open. Here is the strip for $k=3$, straightened out with the start block on the right. Choose rings $3$ and $1$. Either can be reversed independently, giving $2\cdot2=4$ orientations.

[Drawing in the TeX source](../../paper/main.tex#L3885)

In the tensor calculation $(0,1)K^3=(4,0)$. We do not know how to read a tensor contribution off an individual orientation.

For $k=0$ the raw coordinate at $a_0$ is $1+7v^2+11v^4+2v^6$. The matching summand supplies its constant term (see [Lemma 2A.1](../paper.md#thm:flower-pairing)). The other terminal word $a'_0$ has linear coefficient one after correction.

<a name="section-6C"></a>

### 6C. Varying the boundary word

Let $\mathcal A_k$ consist of $\omega=(\mathtt{ABC})^4$ followed by $k$ words of length nine and one of length six, each dominant and balanced.

<a name="prop:strip-sum"></a>

**Lemma 6C.1.** Every nonzero $\mu(\pi(a),y_k)$ for $a\in\mathcal A_k$ is a power of two. Let $[t^j]\Phi_k(t)$ count the words with coefficient $2^j$. Then

$$
\Phi_0(t)=1,\qquad \Phi_1(t)=2+t,\qquad \Phi_{k+2}(t)=3\Phi_{k+1}(t)+(2+t)\Phi_k(t).
$$

In particular, the sum of these mu-coefficients is $4^k$.

<a name="proof-prop:strip-sum"></a>

*Proof of [Lemma 6C.1](#prop:strip-sum).*

Only six of the $42$ possible middle words survive in degree zero. Their transfers on the states $(\mathtt{ABC},*)$ are as follows, with $E_{ij}$ the matrix unit in row $i$ and column $j$, and $K$ the constant transfer for $(\mathtt{ABC})^3$ from the preceding proof.

$$
\begin{array}{lc}\hline \text{middle word}&\text{transfer}\\ \hline \mathtt{ABCABCABC}&K\\ \mathtt{AABBACBCC}, \mathtt{AABCBCABC}&E_{21}\\ \mathtt{ABABACBCC}, \mathtt{ABACBCABC}, \mathtt{ABCAABBCC}&E_{11}\\ \hline \end{array}
$$

The local tables give no transitions to other states. Of the five possible tails, only the two in [Figure 35](#fig:strip-states) contribute in degree one. For instance, with one middle block we use the second row of each matrix since we start at $*$. The three $E_{11}$ words give zero. With tail $\mathtt{ABCABC}$ each $E_{21}$ word gives one and the $K$ word gives two. This is the $2+t$ in $\Phi_1(t)$. A given word specifies at most one path from the initial state $*$, and its terminal word specifies the final state. Thus its nonzero entry is $2^j$, where $j$ counts uses of the weight-two arrow. Mark that arrow by $t$ and sum over all words. This gives

$$
\Phi_k(t)=(0,1)\begin{pmatrix}3&1\\2+t&0\end{pmatrix}^{k}\binom11 .
$$

The characteristic polynomial gives the recurrence. At $t=2$ both row sums are four, giving $\Phi_k(2)=4^k$.

Varying the blocks reduces the all-$\mathtt{ABC}$ length gap by at most $9k+3$, so all words considered have length below $\ell(y_k)$. For comparable pairs the linear term gives $\mu$ as above. For incomparable pairs it vanishes by triangularity. For instance, at $k=1$ the word $\omega\mathtt{AAABBBCCC}\mathtt{AABBCC}$ has gap $29$. Its permutation has eight entries at most $15$ in its first $18$ positions, whereas $y_1$ has nine. Hence the pair is incomparable. Call this word $a$. The first $18$ positions are the $\mathtt C$ and $\mathtt B$ blocks. Count the dots up to height $15$ in these two blocks.

[Drawing in the TeX source](../../paper/main.tex#L4003)

For $\pi(a)\le y_1$ the left count would have to be at least the right count in every such rectangle. The length gap already rules out the reverse inequality. □

<a name="statement-6C.2"></a>

**Example 6C.2.** $\Phi_3(t)=28+16t+t^2$. There are $28$ words with $\mu=1$, sixteen with $\mu=2$ and one with $\mu=4$.

<a name="sub:all-top"></a> <a name="section-6D"></a>

### 6D. The all-top chain

In the strip a single coefficient could be large. What happens if we go back to the overlapping flowers of [Section 3](../paper.md#sec:chains)? Here we let the lower word run through all balanced words of the given length.

Fork the negative legs of the all-top chain in [Section 3](../paper.md#sec:chains), obtaining $W_n^+,R_n^+$ on $3N$ positive ends, where $N=3n+3$ is the number of each letter in their tensor words. Before forking, take the leftmost leg (the lower one in a tie) to be positive. Start just before that leg and read clockwise. Let $c_n^+$ be the leading tensor word of $W_n^+$ and put $y_n^+=\pi(c_n^+)$. For the parabolic subgroup $W_J=S_N\times S_N\times S_N$, write $(S_{3N})^J$ for the minimum-length representatives of the cosets $xW_J$.

<a name="prop:square-mass"></a>

**Lemma 6D.1.** For $x\in(S_{3N})^J$, every $\mu(x,y_n^+)$ is zero or one. The number of ones is

$$
\sum_{x\in(S_{3N})^J}\mu(x,y_n^+)^2= \begin{cases} 66,& n=1,\\ 169\cdot3^{n-2}+9n-2,& n\ge2. \end{cases}
$$

<a name="proof-prop:square-mass"></a>

*Proof.*

By [Lemma 3E.1](../paper.md#thm:chain-order), $W_n-R_n$ is the class of one self-dual indecomposable in characteristic zero. Each fork multiplies its normalized double by $1+v^2$, by digon removal. The forked complement $B_n^+=W_n^+-R_n^+$ still has scalar degree-zero endomorphisms and none in negative degrees. Hence $B_n^+$ is the dual canonical vector with leading word $c_n^+$.

Write $u_a$ for the standard tensor coordinate of $B_n^+$ at $a$. We compare two counts. Closing the web gives the sum of the squares of the linear coefficients. Adding one cell at a time gives the sum of the coefficients themselves. First, the dot product of the standard coordinates of webs $f,g$ on $b$ output legs is $v^b\langle \overline f g\rangle$, extended bilinearly, with the bracket in $v$ as in [Lemma 2B.1](../paper.md#lem:mixed-hom). Indeed, transposing a split gives $v$ times the reflected merge ([G+26c](../paper.md#ref-G26b), §3C). For a cup the factor is $v^2$ since the cup and cap entries on $\mathtt{AC},\mathtt{BB},\mathtt{CA}$ are $(1,v,v^2)$ and $(v^{-2},v^{-1},1)$. Reversing a generator inverts the factor, so the total power of $v$ is the increase in boundary size.

Take just one cup. Cut the circle along the dashed line. Multiply the two weights and include the factor $v^2$ for the two ends. This gives the square of the cup entry in each case.

[Drawing in the TeX source](../../paper/main.tex#L4093)

Now $u_{c_n^+}=1$ and all other $u_a$ lie in $v\mathbb Z[v]$. The leading word contributes just $1$ to the dot product. For every other word the only way to get degree two is to take degree one on both sides of the cut. Thus the coefficient of $v^2$ in the normalized double is $\sum_{a\ne c_n^+}([v]u_a)^2$. For each balanced word $a\ne c_n^+$, $[v]u_a=\mu(\pi(a),y_n^+)$ by the parabolic calculation in [Section 6B](#sub:strip-transfer). [Appendix CB](../paper.md#app:second-coefficient) evaluates this sum of squares, and [Appendix CC](../paper.md#app:row-count) sums the linear terms by adding one cell at a time. Both give $169\cdot3^{n-2}+9n-2$ for $n\ge2$ and $66$ for $n=1$. For example, the two-flower chain gives $185$ both times. A single coefficient of $2$ would contribute $4$ to the sum of squares and only $2$ to the sum. Each $[v]u_a$ is a nonnegative integer, so equality forces every one to be zero or one. □
