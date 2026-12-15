[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=51)

<a name="app:prefix"></a> <a name="section-A"></a>

## Appendix A. The finite prefix calculation

The proof of [Theorem 1E.2](../paper.md#thm:strip) uses only the negative part of the prefix and two constant-term calculations. Start with one input word $s$ of length three on $\mathtt A,\mathtt B,\mathtt C$ in degree zero. Read the operator string for the prefix web $P$ in [Section 6B](../paper.md#sub:strip-transfer) from right to left, building the web in [Figure 36](../paper.md#fig:finite-prefix-web) from the bottom up. The split $Y$ replaces one letter and the H-web $H$ replaces two, using the tensor rules of ([G+26c](../paper.md#ref-G26b), §3C). Add degrees and collect equal words.

Put $\omega=(\mathtt{ABC})^4$. Only three of the $27$ inputs contribute in negative degree. The table lists every such output, each with coefficient one. Here $\mathcal E$ is a set of fourteen words.

$$
\begin{array}{ccc}\hline \text{input}&\text{degree}&\text{output}\\\hline \mathtt{ABC}&-2&\omega\\ \mathtt{ABC}&-1&\mathcal E\\ \mathtt{ACB},\mathtt{BAC}&-1&\omega\\\hline \end{array} \qquad \begin{array}{ll} \text{six words in }\mathcal E &\\[2pt] \mathtt{AABACBBACBCC} & \mathtt{ABCABABACBCC}\\ \mathtt{AABACBCBCABC} & \mathtt{ABCABACBCABC}\\ \mathtt{AABBCCABCABC} & \mathtt{ABCABCAABBCC} \end{array}
$$

The remaining eight words in $\mathcal E$ come from replacing one $\mathtt{ABC}$ in $\omega$ by $\mathtt{ACB}$ or $\mathtt{BAC}$.

Recall from [Section 6B](../paper.md#sub:strip-transfer) that $\tau$ and $\eta$ are the tripod and its merge. Subtracting $v\tau^4\eta$ cancels $v^{-2}\omega$ in the $\mathtt{ABC}$ column. The diagonal correction $\Delta^{-1}$ raises the degree in the three listed columns by one, leaving only polynomial entries. In the corrected prefix the $\mathtt{AAA}$ column has a single constant term, $\mathtt{AABABBAACACC}$ with coefficient one. In the $\omega$ row every three-strand column has constant term zero, and the scalar column $*$ has constant term one. The script `check_strip.py` carries out the same expansion.
