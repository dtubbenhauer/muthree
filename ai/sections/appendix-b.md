[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=51)

<a name="app:faces"></a> <a name="section-B"></a>

## Appendix B. Face counts in the annular webs

Read the web from the inner boundary out. The $L=2m-1$ positions are numbered cyclically from zero. The indices in the moves are taken modulo $L$, with the seam between positions $L-1$ and $0$. Initially position zero carries thickness $N=2m+1$, and every other position is empty. A move of thickness $a$ splits the source strand if any thickness stays behind. It merges two strands if the target is occupied. See [Figure 39](../paper.md#fig:annular-first-sweep).

The index $t$ counts complete sweeps in each direction, starting at zero. In [Figure 38](../paper.md#fig:annular-key) we use $r=m-1-t$, so $m+t\equiv-r\pmod L$. Within a sweep, visit the positions $i$ in the listed order. The first row below gives [Figure 39](../paper.md#fig:annular-first-sweep) at $m=4$, $t=0$. Use all three rows in order to draw the webs in [Figure 37](../paper.md#fig:annular). Here $\varepsilon=m\bmod 2$. The indicator $\mathbf1_E$ is one if $E$ holds and zero otherwise.

$$
\begin{array}{llll}\hline \text{sweep}&t&\text{order of }i&\text{move and thickness}\\ \hline \text{forward}&0,\ldots,m-2&0,\ldots,L-1&i\to i+1,\quad a=m-t+\mathbf1_{\{i<m-1-t\}}\\ \text{partial}& &0,\ldots,L-2-\varepsilon&i\to i+1,\quad a=1\\ \text{backward}&0,\ldots,m-2&L-1,\ldots,0&i+1\to i,\quad a=m-1-t+\mathbf1_{\{i\ge m+t\}}\\ \hline \end{array}
$$

To read the leading term, label each unit of thickness by the period of its input column in the periodic Schur matrix. All labels start at zero. A forward move takes the smallest labels in the source row, and a backward move takes the largest ([LL17](../paper.md#ref-LaiLuo17), Algorithm 3.2 and Lemma 3.3). These choices give the largest term at each move. The bidiagonal multiplication formulas have coefficients in $\mathbb N[v,v^{-1}]$ ([LL17](../paper.md#ref-LaiLuo17), Lemma 3.1), so this term survives. The Demazure product is monotone in Bruhat order, so we can follow the largest term through successive moves. Periodicity subtracts one from each label crossing the seam forwards and adds one on a backward crossing.

In forward sweep $t$ the moving strands have label $-t$. The drop in thickness leaves one at $m-1-t$, and the other $m-t$ cross the seam and return to position zero with label $-(t+1)$. Thus after the forward sweeps position zero holds $m$ zeros and two copies of $1-m$. The partial sweep takes one of the latter to $L-1-\varepsilon$. In backward sweep $t$, $m-t$ strands labelled $t$ cross the seam. One stays at $m+t$ with label $t+1$, and the other $m-1-t$ return to position zero. This gives the induction on $t$ in each direction.

In the longest representative the inverse window decreases within each output block, so the larger input period comes first. Position zero now gives $(m-1,1-m)$. Each position $j=1,\ldots,L-1$ contributes $j+1-m$, with the extra $1-m$ in the last position for even $m$ and the penultimate position for odd $m$. This gives exactly the winding vector $z$ of [Section 7A](../paper.md#sub:annular-reading). For $m=4$ it is $(3,-3,-2,-1,0,1,2,3,-3)$.

For $m\ge4$ the face count has three parts.

**(a)** *Forward bands.* The two arcs between successive bridges have lengths $2$ and $2$, or $1$ and $3$ across the cut. Together with the two bridges they bound a hexagon. There are $(m-2)(m+1)/2$ such faces.

**(b)** *Reversal bands.* Their face lengths are $(5,6,\ldots,6,7)$ and $(7,6,\ldots,6,5)$, with $m$ faces in each band.

**(c)** *Backward bands.* There are $(m-2)(3m+1)/2-\varepsilon$ faces. Number the band between backward sweeps $t$ and $t+1$ by $t$, and put $j=L-1-\varepsilon$, the position where the partial sweep stops. The pentagon lies between positions $j-1$ and $j$ in band $t=j-m-1=m-3-\varepsilon$. For odd $m$ the next band, $t=m-3$, also has a heptagon from $j$ to $0$ across the seam. All other faces in the backward bands are hexagons.

In total there are three pentagons, $2+\varepsilon$ heptagons and

$$
\frac{(m-2)(m+1)}2+2(m-2)+\frac{(m-2)(3m+1)}2-1-2\varepsilon =2m^2-m-7-2\varepsilon
$$

hexagons. The script `check_annular_faces.py` traces the faces from the cyclic edge orders and discards those meeting either boundary.
