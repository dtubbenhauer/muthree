[Contents](README.md) · [Complete text](../paper.md) · [PDF](../../Hexagonal_webs.pdf#page=50)

<a name="sec:methods"></a> <a name="section-8"></a>

## 8. Computations, human contribution and AI declaration

See ([G+26b](../paper.md#ref-Gcode)) for our code repository.

<a name="section-8A"></a>

### 8A. Computations

The source archive includes the programs and exact tables. From the archive root, run `python3 -B code/verify.py` to reproduce the checks below. The binary double and strip use local tables to prove statements for arbitrary lengths. The nil Hecke, charge and annular face checks are for individual examples.

**(a)** *Flowers.* Two counts give the binary scalar, one by multiplying the transfer matrices and one by orienting the red edges. For $n=13$ we also reduce the mixed closure by squares and digons before cutting off any prisms. The double uses six states for ordinary chains and $23$ for binary webs. The full state, cap and matrix tables for binary webs are in `code/binary-double-tables.json`. The program `code/binary_matrix_audit.py` recomputes them independently.

**(b)** *Flags.* Tropical braid moves and standardization of the boundary-depth tableaux give the Schubert labels. In $S_8$ and $S_{13}$ the nil Hecke calculation gives the local forms directly. In $S_{18}$ we use Bruhat order to discard masks that cannot reach the lower label $x$ in [Example 4E.2](../paper.md#ex:three-flower-form).

**(c)** *Finite coefficients.* Direct contraction gives $66$, $185$ and $532$ degree-one coordinates for the open all-top chains of one, two and three flowers, respectively. For the strip, `code/check_strip.py` verifies all $27$ prefix columns, $42$ middle readouts and five terminal readouts. The script `code/check_strip_faces.py` checks the strip's six-cycles and their attachments.

**(d)** *Annular coefficients.* The charge checks run through $m=7$ and the face counts through $m=30$. The optional SageMath checks compare the first three Kostka–Foulkes coefficients with the staircase calculation and the mean charge with root-weight multiplicities.

<a name="section-8B"></a>

### 8B. Human contribution

This paper has a slightly convoluted, but very human, history. In another world, it could have been part of the third author's PhD thesis. Modulo memory flaws, here is how it went.

While working on ([M+14](../paper.md#ref-MPT14)), Mackaay, Pan and the third author talked about studying the modular behavior of foams. The verdict at the time was “no one cares” (blissful ignorance) so the paper stayed over $\mathbb{C}$. The connections were already there, albeit not in a fully fledged form. Ben Webster had suggested using skew Howe duality to relate the web algebra to cyclotomic KLR algebras ([M+14](../paper.md#ref-MPT14), Proposition 5.18), and Mackaay and the fourth author had related the diagrammatic Soergel category to foams ([MV10](../paper.md#ref-MV10)). The flower was also already there and one of the examples that mattered. The authors of ([M+14](../paper.md#ref-MPT14)) missed it in the first arXiv version, and Mikhail Khovanov pointed it out to them.

Anyway, that is how life goes, and it took about fifteen years and the work on ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)) for us to come back to the modular question. From there it went much as in those papers, and was short and sweet. The other directions are natural continuations of ([G+26c](../paper.md#ref-G26b), [G+26a](../paper.md#ref-G26a)).

<a name="section-8C"></a>

### 8C. AI declaration

We knew what should work, and ChatGPT and Codex helped with the missing pieces, from exploring constructions and developing mathematical arguments to implementing and running the checks, drawing figures, and drafting and revising the manuscript.
