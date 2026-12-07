[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=40)

<a name="app:prefix"></a> <a name="section-A"></a>

## Appendix A. The finite prefix calculation

The proof of [Theorem 1E.2](../paper.md#thm:strip) uses only the negative part of the prefix and two constant-term calculations. Start with one input word $s$ of length three on $\mathrm{A},\mathrm{B},\mathrm{C}$ in degree zero. Read the operator string for $P$ in [Section 6B](../paper.md#sub:strip-transfer) from right to left, building the web in [Figure 36](../paper.md#fig:finite-prefix-web) from the bottom up. At each $Y$ replace one letter, and at each $H$ replace two, using the tensor rules of ([G+26c](../paper.md#ref-G26b), §3C). Add degrees and collect equal words.

Put $\omega=(\mathrm{ABC})^4$. Only three of the $27$ inputs contribute in negative degree. The table lists every such output, each with coefficient one. Here $\mathcal E$ is a set of fourteen words.

$$
\begin{array}{ccc}
\text{input}&\text{degree}&\text{output}\\\hline 
\mathrm{ABC}&-2&\omega\\
\mathrm{ABC}&-1&\mathcal E\\
\mathrm{ACB},\mathrm{BAC}&-1&\omega\\
\end{array}
\qquad
\begin{array}{ll}
\text{six words in }\mathcal E &\\[2pt]
\mathtt{AABACBBACBCC} & \mathtt{ABCABABACBCC}\\
\mathtt{AABACBCBCABC} & \mathtt{ABCABACBCABC}\\
\mathtt{AABBCCABCABC} & \mathtt{ABCABCAABBCC}
\end{array}
$$

The remaining eight words in $\mathcal E$ come from replacing one $\mathrm{ABC}$ in $\omega$ by $\mathrm{ACB}$ or $\mathrm{BAC}$.

Recall from [Section 6B](../paper.md#sub:strip-transfer) that $\tau$ and $\eta$ are the tripod and its merge. Subtracting $v\tau^4\eta$ cancels $v^{-2}\omega$ in the $\mathrm{ABC}$ column. Multiplication by $\Delta^{-1}$ raises the degree in the three listed columns by one, leaving only polynomial entries. In the corrected prefix the $\mathrm{AAA}$ column has a single constant term, $\mathtt{AABABBAACACC}$ with coefficient one. In the $\omega$ row every three-strand column has constant term zero, and the scalar column $*$ has constant term one. The script `check_strip.py` carries out the same expansion.
