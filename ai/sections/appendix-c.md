[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=52)

<a name="app:double"></a> <a name="section-C"></a>

## Appendix C. The double of a flower chain

<a name="section-CA"></a>

### CA. Six states at a join

Let $W_n$ be the marked chain of $n$ flowers and $R_n$ its matching as in [Section 3](../paper.md#sec:chains). Cut the chain just before the first gray leg at a join. The cut meets three strands. Doubling the web gives six ends, and reduction at these ends gives the six webs below. Number the three strands from the bottom and read products from left to right.

[Drawing](../../paper/figures/interface-webs.tex)

The double $\overline W_nW_n$ is obtained by gluing $W_n$ to its reflection along the boundary.

<a name="lem:ordinary-chain-double"></a>

**Lemma CA.1.** For every marking of $W_n$, the bracket $\langle \overline W_nW_n\rangle$ has degree $6n+6$ and leading coefficient two.

<a name="proof-lem:ordinary-chain-double"></a>

*Proof.*

For $n\ge2$ the left cap gives a row $L$. An interior flower with its preceding join gives a matrix $M_\sigma$, and the right cap with its join gives a column $R_\sigma$. Write $\sigma_j\in\{\mathtt T,\mathtt B\}$ for the top or bottom mark at the $j$th join from the left. The bracket is

$$
L M_{\sigma_1}\cdots M_{\sigma_{n-2}}R_{\sigma_{n-1}}.
$$

Set $s_i=\deg L_i$. In the order of the six webs above, $s=(5,4,4,6,3,3)$. The following entries record the degree lost on passing from state $i$ to state $j$, and on closing at the right cap. The row and column labels $1,h_2,h_1,d,h_1h_2,h_2h_1$ name the six pictured webs.

$$
\begin{array}{c|rrrrrr|r} &1&h_2&h_1&d&h_1h_2&h_2h_1& R_{\mathtt T}\\\hline 1 &0&0&0&2&0&0&0\\ h_2 &2&2&2&4&2&2&2\\ h_1 &2&0&0&2&0&0&2\\ d &2&0&0&0&0&0&0\\ h_1h_2 &4&2&2&4&2&2&4\\ h_2h_1 &4&2&2&4&2&2&4 \end{array} \quad \begin{aligned} \mathrm{loss}(i,j)&=6+s_j-s_i-\deg(M_{\mathtt T})_{ij},\\ \mathrm{loss}(i,R_{\mathtt T})&=18-s_i-\deg(R_{\mathtt T})_i. \end{aligned}
$$

For the bottom mark interchange $h_1,h_2$ and $h_1h_2,h_2h_1$. To obtain a row, glue its pictured web to the left ends of the middle piece and resolve. A digon adds one to the degree, a circle adds two, and a square gives the larger degree of its two resolutions. In a tie add the leading coefficients. The same rule computes the caps. At $1,d$ the left cap, the diagonal transition and the right cap each have leading coefficient one. The file `double_transfer.py` also compares the Laurent polynomials with uncut reductions through three flowers.

The losses along a path add up to $18+6(n-2)$ minus its degree. By the cap column, a path of zero loss must end at $1$ or $d$. In the column for each of these states only the diagonal entry is zero, for either mark. Reading backwards gives two constant paths, each with leading coefficient one. For $n=1$ use direct reduction or the two unshifted summands of ([KK99](../paper.md#ref-KK99), Theorem 4). □

<a name="app:second-coefficient"></a> <a name="section-CB"></a>

### CB. The second coefficient

In this subsection and the next, put every mark on top. We need the coefficient two degrees below the leading term of the double. The bracket is invariant under $v\mapsto v^{-1}$, so this is the coefficient of $v^2$ in the normalized double of [Section 6D](../paper.md#sub:all-top). Set $t=v^{-2}$ and remove the top powers allowed above by putting

$$
\tilde L_i=v^{-s_i}L_i,\qquad \tilde M_{ij}=v^{s_i-s_j-6}(M_{\mathtt T})_{ij},\qquad \tilde R_i=v^{s_i-18}(R_{\mathtt T})_i.
$$

These entries are polynomials in $t$. Write $l_j,r_j$ for the coefficients of $t^j$ in the row and column, and $C,D$ for the constant and linear coefficients of $\tilde M$. The local reductions give

$$
\begin{aligned} l_0&=(1,9,9,1,11,11),& r_0&=(1,0,0,1,0,0)^{\mathsf T},& Cr_0&=r_0,\\ g&=(C-I)r_1+Dr_0,& g&=(61,0,26,62,0,0)^{\mathsf T},\\ Cg-g&=52h,& h&=(2,0,1,2,0,0)^{\mathsf T},& Ch&=3h. \end{aligned}
$$

Put $A_k=[t](\tilde L\tilde M^k\tilde R)$. The caps give $A_0=209$. Since $Cr_0=r_0$, subtracting two consecutive products gives $A_{k+1}-A_k=l_0C^kg=338\cdot3^k+19$. With $k=n-2$ this gives the first row of the table below. The next two rows follow from the prism formula of [Lemma 3C.1](../paper.md#lem:chain-closure) and $\langle \overline R_nR_n\rangle=[3]^{3n+3}$. Recall that $[3]=v^2+1+v^{-2}$. Write $B_n=W_n-R_n$ for the class of the characteristic-zero complement in the web space. Each entry is the coefficient of $t$ after division by $v^{6n+6}$ in the corresponding bracket.

$$
\begin{array}{l|c|l} &n=1&n\ge2\\\hline \overline W_nW_n &80&169\cdot3^{n-2}+19n+2\\ \overline W_nR_n &13&8n+5\\ \overline R_nR_n &6&3n+3\\\hline \overline B_nB_n &60&169\cdot3^{n-2}+6n-5 \end{array}
$$

The two mixed terms agree by symmetry. Each of the $3n+3$ forks adds a digon and a boundary point, multiplying the normalized double by $1+v^2$. The constant term of the normalized double of $B_n$ is one, so the forks add $3n+3$ to its second coefficient. Thus the square sum of [Lemma 6D.1](../paper.md#prop:square-mass) is $66$ for $n=1$ and $169\cdot3^{n-2}+9n-2$ otherwise. The local calculation is in `square_mass.py`. Direct contraction of the first three open webs is in `tensor_mass.py`.

<a name="app:row-count"></a> <a name="section-CC"></a>

### CC. Counting the degree-one coordinates

We now use the same transfer notation for the $27$ color triples in place of the six webs of the preceding calculation. Cut the all-top chain on either side of an interior flower. The three horizontal stubs on each side of [Figure 42](#fig:open-chain-cell) mark a cut. Their colors are shared by successive cells.

<a name="fig:open-chain-cell"></a>

**Figure 42.** One all-top cell. Bending the west inputs exposes $a^+,b^+,c^+$. The three east outputs are negative. [Drawing](../../Hexagonal_webs.pdf#page=54)

Write $F(f)$ for the sum of all standard tensor coordinates of $f$. Recall that $B_n^+=W_n^+-R_n^+$ is the difference of the forked web and its forked matching. For each fixed input a fork has two terms of weights $1,v$, and a cup has weights $1,v,v^2$. With $N=3n+3$ forks, we get

$$
F(B_n^+)=(1+v)^N\big(F(W_n)-(1+v+v^2)^N\big).
$$

The two terms in parentheses have constant terms $2$ and $1$. The forks therefore contribute $N$ to the linear coefficient, and subtracting the matching contributes $-N$. Hence $[v]F(B_n^+)=[v]F(W_n)$.

For a coloring of [Figure 42](#fig:open-chain-cell), require distinct colors at every vertex. An exposed edge of color $a$ has label $a$ if positive and $2-a$ if negative, with $\mathtt A,\mathtt B,\mathtt C=0,1,2$. Use the boundary orientation of [Section 6D](../paper.md#sub:all-top). From the western cut the clockwise output signs of the cell are $(+,-,-,+)$ across the top, $(-,-,-)$ down the eastern cut, and $(+,-)$ across the bottom. For labels $i,j$ on the two parallel sides of a split or merge use the weights

$$
w_{\mathrm{split}}(i,j)=v^{\mathbf1_{i>j}},\qquad w_{\mathrm{merge}}(i,j)=v^{-\mathbf1_{i<j}}.
$$

Bending the west inputs adds three cups $\mathtt{AC}+v\mathtt{BB}+v^2\mathtt{CA}$. Divide out $v^{a+b+c}$, their weight for the west triple in the picture, where $a,b,c$ are the three cut colors from bottom to top. Sum over colorings with both triples of colors on the cuts fixed to get a $27$-by-$27$ matrix $M$. The same rules give a row $l$ for the left cap and a column $r$ for the right cap, bending only the latter's inputs. Thus $F(W_n)=lM^{n-2}r$ for $n\ge2$.

For cut triples $000,001,\ldots,222$ in lexicographic order put

$$
(s_i)=(2,2,2,1,1,1,2,2,3; 1,1,1,0,0,1,1,1,2; 1,1,2,1,1,1,2,2,3).
$$

Multiply $l_i,M_{ij},r_i$ by $v^{-s_i},v^{s_i-s_j},v^{s_i}$, respectively. These changes cancel at each cut and leave polynomial entries. Write $\tilde l,\tilde M,\tilde r$ for the resulting row, matrix and column. Write $C,D$ for the constant and linear coefficients of $\tilde M$ and $l^{(j)},r^{(j)}$ for the coefficients of $v^j$ in $\tilde l,\tilde r$. For example, with cut triples $111$ and $122$, the free legs have color words $211020$ and $011220$, read clockwise from the upper left. The split, merge and net cup exponents give $8-7+2=3$ and $6-6+2=2$. Thus $M_{111,122}=v^3+v^2$. The shift $s_{111}-s_{122}=-2$ gives $\tilde M_{111,122}=1+v$, so $C_{111,122}=D_{111,122}=1$. The coloring rules give $l^{(0)}r^{(0)}=2$, $Cr^{(0)}=r^{(0)}$, $l^{(1)}r^{(0)}+l^{(0)}r^{(1)}=185$. Put

$$
g=(C-I)r^{(1)}+Dr^{(0)},\qquad h=Cg-g.
$$

The only nonzero entries of $g$ and $h$, as computed by the same rules in `color_transfer.py`, are

$$
\begin{array}{c|rrrrrrr} &010&011&012&110&111&120&121\\ \hline g&26&26&52&35&35&26&26\\ h&52&52&104&52&52&52&52 \end{array} \qquad Ch=3h,\quad l^{(0)}g=347,\quad l^{(0)}h=676.
$$

Let $T_j=[v]\bigl(\tilde l\tilde M^j\tilde r\bigr)$. Taking the linear term when one more cell is inserted gives

$$
T_{j+1}-T_j=l^{(0)}C^jg=347+676\frac{3^j-1}{2}=338\cdot3^j+9.
$$

Summing from $T_0=185$ gives $T_{n-2}=169\cdot3^{n-2}+9n-2$. For one flower, direct contraction gives $[v]F(W_1)=66$. Keeping the individual words in `tensor_mass.py` also gives $66$, $185$ and $532$ distinct linear terms for chains of one, two and three flowers, respectively.

<a name="app:four-rails"></a> <a name="section-CD"></a>

### CD. Four strands for the binary web

Cut inside a polygon cell of the signed binary web $W_n^{\mathrm b}$ of [Section 3G](../paper.md#sub:binary). From bottom to top the dashed line meets the lower rim, the lower and upper sides of the cell cycle, and the upper rim. Writing $i'$ for the reflection of port $i$, the boundary darts $0,\ldots,7$ in the tables correspond in order to $1,2,3,4,4',3',2',1'$. The four webs on the right are the only states that can occur on a top-degree path. Each state has the four original ends on its left and their reflections on its right.

[Drawing](../../paper/figures/binary-cut.tex) · [Drawing](../../paper/figures/binary-four-state-grid.tex)

The following convention puts consecutive cuts in the same positions even when several hexagons lie on one rail. The letter $A$ adds the top-rail hexagon with corners $X,Y$, and $D$ adds a bottom-marked rung. From left to right the vertices belong to the following pieces.

$$
\begin{array}{c|l} \text{piece} & \text{vertices assigned to it}\\\hline \text{left cap} & \text{left closing cell and first rung}\\ A & X,Y\text{ and the four outer vertices of the added hexagon}\\ D & \text{last bivalent vertex on each rail of the base cell and the next rung}\\ \text{right cap} & \text{last two bivalent vertices and right closing cell}. \end{array}
$$

Assign both cycle vertices over a polygon edge to the later of its two endpoint pieces. The two legs at each marked corner stay with that corner. In particular, the two filled ports pass straight through an $A$, from $1$ to $1$ and from $2$ to $2$, and likewise on the reflected sheet.

<a name="lem:binary-top-degree"></a>

**Lemma CD.1.** The bracket of the double of $W_n^{\mathrm b}$ has degree equal to its number of legs and leading coefficient two.

<a name="proof-lem:binary-top-degree"></a>

*Proof.*

For $n\ge4$, reduce the doubled left cap and close the resulting set of states under adjoining $A$ and $D$. This gives $23$ reduced webs on eight ends. Let $L_i,R_i$ be the left and right cap coefficients at state $i$, and $m^\sigma_{ij}$ the degree of the coefficient of the transition $i\to j$ on a letter $\sigma\in\{A,D\}$, with $\deg0=-\infty$. Write $|A|=10$, $|D|=6$ for their leg counts.

We bound the degree coming from each side of a cut. For a cut in state $i$, the numbers $s_i,t_i$ below bound the respective contributions after subtracting the leg counts of the letters on that side. Indices follow the edge encodings in `binary-double-tables.json`.

$$
\begin{array}{c|rrrrrrrrrrrr} i&0&1&2&3&4&5&6&7&8&9&10&11\\\hline s_i&4&4&4&6&3&3&-1&3&7&3&-1&3\\ t_i&20&18&18&18&19&17&19&17&17&17&19&17\\[2pt] i&12&13&14&15&16&17&18&19&20&21&22&\\\hline s_i&3&2&6&0&4&6&0&2&3&3&1&\\ t_i&19&18&16&18&16&18&18&18&17&17&19& \end{array}
$$

Indeed, digon and square resolution of the caps and the two local pieces gives

$$
\deg L_i\le s_i,\qquad s_i+m^\sigma_{ij}\le \lvert\sigma\rvert+s_j,\qquad \deg R_i\le t_i,\qquad m^\sigma_{ij}+t_j\le \lvert\sigma\rvert+t_i.
$$

The first two inequalities propagate the left bound one letter at a time, and the last two propagate the right bound. The full Laurent entries are in the same data file, generated by `binary_double_transfer.py` from the two local pieces for $A$ and $D$.

For example, append $D$ to $P$ (state $0$). The four reduction branches ending at $T$ (state $17$) remove $8,6,6,4$ digons and no circles. The entry is $[2]^8+2[2]^6+[2]^4$, where $[2]=v+v^{-1}$, so the leading term is $v^8$. Both bounds are equalities, $s_0+8=|D|+s_{17}=12$ and $8+t_{17}=|D|+t_0=26$. The transition to state $14$ also has degree $8$, but $8+t_{14}=24<26$.

The table gives $s_i+t_i\le24$. Equality holds only at the four pictured states $P,I,H,T$, with indices $0,3,8,17$. Thus a path can attain the leg count $24+10\#A+6\#D$ of $W_n^{\mathrm b}$ only if it visits these states at every cut and attains both bounds there. The left cap attains its bound at $H,T$, the right cap at all four. For each letter $\sigma$ and source state $i$, the table gives the unique target attaining both bounds.

$$
\begin{array}{c|cccc} \sigma\backslash i&P&I&H&T\\\hline A&P&I&I&P\\ D&T&H&H&T \end{array}
$$

[Drawing](../../paper/figures/binary-thirteen-top-paths.pdf)

All the cap and transition terms used here have leading coefficient one. Either starting state determines one path for any word, so the top coefficient is two. For $n=2,3$ use the one- and two-flower cases of [Lemma CA.1](#lem:ordinary-chain-double), giving degrees $12,18$. □
