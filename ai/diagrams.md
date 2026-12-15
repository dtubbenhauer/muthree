# Diagram descriptions

The blue web, its red graph and its matching carry different data. In the web, filled trivalent vertices are sources and open ones are sinks. In the red graph, a fitting orientation gives each selected $2k$-gon at least $k-2$ outgoing arrows. If the graph is exact, every fitting orientation gives each such face exactly $k-2$. A dashed boundary mark specifies a cut, which enters the permutation labels. See [the first flower](paper.md#fig:flower) and [the definition of a fitting orientation](paper.md#def:red-fitting).

## How to read the main constructions

- **Integer pairing.** On one flower, follow the red ring in either direction. In a chain, an octagon requires two outgoing edges. On the binary web for $13$, each added hexagon above the rail doubles the first partial count. [Single flower](paper.md#fig:flower) · [Binary rails](paper.md#fig:binary)
- **Schubert labels.** Read the signed boundary clockwise from a common gap on the web and matching. On a permutation plot, column $i$ contains the point at height $w(i)$. Moving the gap on one web can give different shapes with the same orientation count. [Two cuts](paper.md#fig:flag-two-cuts)
- **Honeycomb.** Compare the two interior colorings with the same exterior. Each matching arc joins equal-colored ends. Retracting any subset of the disjoint flowers gives the intermediate coloring space in the projector proof. [Color switch](paper.md#fig:colorings) · [Proof](paper.md#proof-lem:packing-projectors)
- **Finite strip.** From the marked leg read counterclockwise. For the transfer diagram start at $*$ and read one arrow per block. [Strips](paper.md#fig:strip) · [States](paper.md#fig:strip-states)
- **Annulus.** Read the web from the inner boundary to the outer boundary. In the cut-open strip, an edge exiting on the right re-enters at the same height on the left. The red numbers give the sizes of the nonhexagonal faces. [Near-Steinberg webs](paper.md#fig:annular) · [Drawing conventions](paper.md#fig:annular-key) · [Sweep](paper.md#fig:annular-first-sweep) · [Face count](paper.md#app:faces)

## Numbered figures

**[Figure 1](paper.md#fig:flower)** Three overlapping flowers with white centers and blue petals. On the right are the flower $W$, its matching $R$ and the two orientations of the red ring. The reduction foam is $h\colon W\to R$ and its reflection is $i\colon R\to W$. Filled vertices of the blue web are sources and open vertices are sinks. [PDF p. 1](../Hexagonal_webs.pdf#page=1) · [pavement-flowers.pdf](../paper/figures/pavement-flowers.pdf) · [flower-opening.tex](../paper/figures/flower-opening.tex) · [flower-orientations.tex](../paper/figures/flower-orientations.tex)

**[Figure 2](paper.md#fig:opening-shape)** A daffodil and the $\mathfrak{sl}_3$ flower web. The red dash marks the $S_9$ cut. Its RSK shape is $(5,3,1)$. [PDF p. 2](../Hexagonal_webs.pdf#page=2) · [opening-daffodil.png](../paper/figures/opening-daffodil.png) · [layout and annotations](../paper/main.tex#L260)

**[Figure 3](paper.md#fig:first-counts)** The first three chains. Above, the red rings run through the petals of the blue web. The yellow face at each join is the octagon. Below, a filled red vertex needs two outgoing arrows, corresponding to an octagon, and an open one needs one. [PDF p. 3](../Hexagonal_webs.pdf#page=3) · [first-red-graphs.tex](../paper/figures/first-red-graphs.tex)

**[Figure 4](paper.md#fig:intro-six)** The red graph with the extra hexagon $A$, its $34$-leg web with the cut marked, and the two permutations in $S_{25}$. A dot in column $i$ gives the permutation value, counted from below. The darker grid lines mark blocks of five. [PDF p. 5](../Hexagonal_webs.pdf#page=5) · [glimpse-six.tex](../paper/figures/glimpse-six.tex) · [glimpse-six-flags.tex](../paper/figures/glimpse-six-flags.tex)

**[Figure 5](paper.md#fig:glimpse-flags)** The red graph of seventeen flowers, with bivalent paths contracted. Each letter marks the top or bottom of its rung. Filled vertices need two outgoing arrows and open vertices need one. The dashed cuts give the two partial orientation counts. [PDF p. 6](../Hexagonal_webs.pdf#page=6) · [glimpse-flags.tex](../paper/figures/glimpse-flags.tex)

**[Figure 6](paper.md#fig:intro-families)** Seven flowers (disk), two flower centers joined by a connector (strip), and a flower on an annulus cut open along the dashed seam (annulus). The pink hexagon in the last panel is the center of the flower. [PDF p. 6](../Hexagonal_webs.pdf#page=6) · [glimpse-disk-panel.tex](../paper/figures/glimpse-disk-panel.tex) · [glimpse-strip-panel.tex](../paper/figures/glimpse-strip-panel.tex) · [glimpse-annulus.tex](../paper/figures/glimpse-annulus.tex) · [near_steinberg_strips.pdf](../paper/figures/near_steinberg_strips.pdf)

**[Figure 7](paper.md#fig:background-web)** The three Kuperberg bracket relations inside a disk. Filled vertices are sources and open vertices are sinks. Here $[2]=v+v^{-1}$ and $[3]=v^2+1+v^{-2}$. The exponent of $v$ records degree. [PDF p. 9](../Hexagonal_webs.pdf#page=9) · [background-web.tex](../paper/figures/background-web.tex)

**[Figure 8](paper.md#fig:background-foam)** In the identity foam $Y\times[0,1]$, the vertex of the tripod $Y$ traces the red seam. On the right, glue the cap to the dotted cup along the dashed circle. The resulting one-dot sphere evaluates to zero. [PDF p. 10](../Hexagonal_webs.pdf#page=10) · [background-foam.tex](../paper/figures/background-foam.tex)

**[Figure 9](paper.md#fig:background-zip)** The zip foam and three horizontal slices. The seam reaches its lowest point at $t=0$. Above it, each slice meets the seam twice, once at the source and once at the sink. Read backwards for an unzip. [PDF p. 10](../Hexagonal_webs.pdf#page=10) · [background-zip.tex](../paper/figures/background-zip.tex) · [layout and annotations](../paper/main.tex#L916)

**[Figure 10](paper.md#fig:matching-closures)** Glue the reflected $A$ below the dashed line. Closing it with $A$ gives two circles, with $B$ one. The graded ranks of $\operatorname{End}(A)$ and $\operatorname{Hom}(A,B)$ are $v^4[3]^2$ and $v^4[3]$, respectively. The saddle bends to a disk filling $\overline A B$. With zero, one or two dots it gives a basis of $\operatorname{Hom}(A,B)$. [PDF p. 10](../Hexagonal_webs.pdf#page=10) · [matching-closures.tex](../paper/figures/matching-closures.tex) · [matching-saddle.pdf](../paper/figures/matching-saddle.pdf) · [layout and annotations](../paper/main.tex#L974)

**[Figure 11](paper.md#fig:red-selection)** One selected face leaves a gray end. Two force a red edge. With three, the crossed edges of the web would meet at the vertex. [PDF p. 11](../Hexagonal_webs.pdf#page=11) · [red-face-selection.tex](../paper/figures/red-face-selection.tex)

**[Figure 12](paper.md#fig:background-reduction)** The flower foam $h\colon W\to R$. The gray-green petal $f$ is the same in the web and the foam. Unzip the six web edges crossed by the red cycle. Each shaded face becomes a digon. At $f$, removing the digon joins $a$ to $a'$. [PDF p. 11](../Hexagonal_webs.pdf#page=11) · [background-reduction.tex](../paper/figures/background-reduction.tex) · [flower-foam.pdf](../paper/figures/flower-foam.pdf) · [petal-foam.pdf](../paper/figures/petal-foam.pdf) · [layout and annotations](../paper/main.tex#L1033)

**[Figure 13](paper.md#fig:red-fit)** Every petal on the left sends out one arrow. Reversing the top edge gives levels $+1$ and $-1$. Only the two cyclic orientations fit. The cycle is minimal. Any proper nonempty subset induces a forest, with too few edges to supply one outgoing arrow per hexagon. [PDF p. 12](../Hexagonal_webs.pdf#page=12) · [red-orientation-test.tex](../paper/figures/red-orientation-test.tex) · [flower-edge-resolution.pdf](../paper/figures/flower-edge-resolution.pdf)

**[Figure 14](paper.md#fig:flower-prism)** Closing the flower with its matching puts one digon on each side of the outer hexagon. Each red arc belongs to the matching. Removing the six digons leaves the hexagonal prism. The undotted foam removes the six digons. Each digon contributes $[2]$ to the bracket. [PDF p. 12](../Hexagonal_webs.pdf#page=12) · [flower-prism.tex](../paper/figures/flower-prism.tex) · [prism-digon-foam.pdf](../paper/figures/prism-digon-foam.pdf)

**[Figure 15](paper.md#fig:theta)** The two-flower web has three fitting orientations, one for each bold route from $B$ to $A$. Thus $hi=\pm3\,\operatorname{id}$ on the reduced matching. Both ends of $AB$ have red degree three. The octagon $A$ has $8-2\cdot3=2$ gray legs and needs two outgoing arrows. The hexagon $B$ has no gray legs and needs one outgoing arrow. Each bivalent hexagon forces the next arrow along its route. [PDF p. 13](../Hexagonal_webs.pdf#page=13) · [two-flower-theta.pdf](../paper/figures/two-flower-theta.pdf) · [red-theta-count.tex](../paper/figures/red-theta-count.tex)

**[Figure 16](paper.md#fig:chain)** Five flowers, marked top, bottom, top, bottom. Suppressing the bivalent red paths gives the ladder below. Its arrows show one of the thirteen fitting orientations. [PDF p. 14](../Hexagonal_webs.pdf#page=14) · [ladder-rung-states.pdf](../paper/figures/ladder-rung-states.pdf)

**[Figure 17](paper.md#fig:prism)** Cut the closed web along the dashed line. The three cut signs agree. Replacing the left piece by a tripod, in red on the right, removes one flower. [PDF p. 15](../Hexagonal_webs.pdf#page=15) · [prism-join.pdf](../paper/figures/prism-join.pdf)

**[Figure 18](paper.md#fig:colored-three)** Three all-top flowers. The two octagons are yellow. The long arcs have colors $\alpha=0$ and $\beta=1$, alternating across the red graph. A boundary leg and an edge between selected faces both have color $\zeta$. [PDF p. 16](../Hexagonal_webs.pdf#page=16) · [three-flower-pigments.tex](../paper/figures/three-flower-pigments.tex)

**[Figure 19](paper.md#fig:local-colors)** A zip followed by its reflection gives $\pm(x-y)$ for distinct colors. The gray legs of a digon agree, and closing a circle of color $x$ gives $\pm1/P'(x)$. [PDF p. 16](../Hexagonal_webs.pdf#page=16) · [colored-zip-reflection.pdf](../paper/figures/colored-zip-reflection.pdf) · [local-pigments.tex](../paper/figures/local-pigments.tex)

**[Figure 20](paper.md#fig:fork-arc)** A fork at the negative end turns one matching arc into an all-positive tripod. Grafting the reflected fork onto the two new ends gives a digon. Removing it recovers the arc in shifts $-1$ and $1$. [PDF p. 18](../Hexagonal_webs.pdf#page=18) · [fork-on-an-arc.tex](../paper/figures/fork-on-an-arc.tex)

**[Figure 21](paper.md#fig:rail-choices)** Read the top rail from left to right. A leftward rail has two extensions across the hexagon, a rightward rail has one. The filled vertex $X$ needs two outgoing arrows, the open vertex $Y$ one. [PDF p. 18](../Hexagonal_webs.pdf#page=18) · [rail-orientations.tex](../paper/figures/rail-orientations.tex)

**[Figure 22](paper.md#fig:binary)** The red graph for $13$ and its $56$-leg web $W_{13}^{\mathrm b}$. In the upper picture the two hexagons above the rail double the first entry. Filled vertices have outdegree two, all others have outdegree one. Below, each pair of neighboring legs comes from a single corner. [PDF p. 19](../Hexagonal_webs.pdf#page=19) · [binary-thirteen-count.pdf](../paper/figures/binary-thirteen-count.pdf) · [binary13-web.tex](../paper/figures/binary13-web.tex)

**[Figure 23](paper.md#fig:red-corner)** A corner between cells $C_1,C_2$ gives a hexagon. Marking the corner adds two legs and makes it an octagon. [PDF p. 19](../Hexagonal_webs.pdf#page=19) · [red-corner-web.tex](../paper/figures/red-corner-web.tex)

**[Figure 24](paper.md#fig:two-flags)** The cut of the flower $W$ and the matching $R$. Read the boundary weights clockwise from the red mark. On the right the two flags meet in dimension eight, with arrows denoting inclusions. [PDF p. 21](../Hexagonal_webs.pdf#page=21) · [braden-first-leg.pdf](../paper/figures/braden-first-leg.pdf#page=1) · [two-flags.tex](../paper/figures/two-flags.tex)

**[Figure 25](paper.md#fig:braden)** From the matching $R$ and the flower $W$ to Braden's pair. The middle tableaux determine the dots by inverse RSK. Read each dot's height from below, going left to right. [PDF p. 22](../Hexagonal_webs.pdf#page=22) · [braden-first-leg.pdf](../paper/figures/braden-first-leg.pdf#page=2)

**[Figure 26](paper.md#fig:flag-two-cuts)** Two cuts of the same web and its matching. Moving clockwise from $a$ to $b$ takes the cut from inside a pair to between pairs. The diagrams below give the shape of $w$ at each cut. Filled boundary points have weight two and open ones weight one. [PDF p. 27](../Hexagonal_webs.pdf#page=27) · [flag-two-cuts.tex](../paper/figures/flag-two-cuts.tex)

**[Figure 27](paper.md#fig:layered)** Two strata in $Y_5$. The shaded prefix agrees with $b_5$. The web prescribes the relative order of the remaining dots. In each panel, column $i$ records the value in position $i$, counted from below. [PDF p. 30](../Hexagonal_webs.pdf#page=30) · [layered-strata.tex](../paper/figures/layered-strata.tex)

**[Figure 28](paper.md#fig:speyer-flower-lattice)** The contracted red graph of the all-top chain of thirteen flowers. The downward route $i$ determines a directed cycle, shown in blue for $i=6$. Leaving the arrows as drawn or reversing one cycle gives the fourteen fitting orientations. [PDF p. 34](../Hexagonal_webs.pdf#page=34) · [speyer-flower-lattice.tex](../paper/figures/speyer-flower-lattice.tex)

**[Figure 29](paper.md#fig:where-flowers-grow)** Each cell depicts a bounded face. The strip has no complete flower. The patch has three disjoint flowers, outlined in red. [PDF p. 34](../Hexagonal_webs.pdf#page=34) · [torsion-proliferation-packing.pdf](../paper/figures/torsion-proliferation-packing.pdf)

**[Figure 30](paper.md#fig:torsion-explosion-optimization)** Two marked dissections with the same boundary cost. On the right, the two states of the shaded middle cell give $25$ and $16$ fitting orientations. Filled vertices need two outgoing arrows, open vertices one. [PDF p. 35](../Hexagonal_webs.pdf#page=35) · [branched-flower-optimization.pdf](../paper/figures/branched-flower-optimization.pdf)

**[Figure 31](paper.md#fig:packing)** Seven disjoint flowers. Reducing the seven dashed rings gives scalar $\pm 2^7$. Keeping the individual rings gives $2^7$ orthogonal projectors. [PDF p. 36](../Hexagonal_webs.pdf#page=36) · [honeycomb-two-projectors.pdf](../paper/figures/honeycomb-two-projectors.pdf)

**[Figure 32](paper.md#fig:colorings)** The two colors around the central hexagon can be interchanged with the exterior fixed. Each arc in the reduction joins two ends of the same color. [PDF p. 37](../Hexagonal_webs.pdf#page=37) · [flower_colorings.pdf](../paper/figures/flower_colorings.pdf)

**[Figure 33](paper.md#fig:honeycomb-dual)** The seven-hexagon web $H_1$ and its dual diskoid. The shaded triangle joins the centers of the three faces at one web vertex. The central hexagon gives the marked vertex of degree six. Each of the twelve legs meets one boundary edge. [PDF p. 38](../Hexagonal_webs.pdf#page=38) · [honeycomb-dual.tex](../paper/figures/honeycomb-dual.tex)

**[Figure 34](paper.md#fig:strip)** The strips for $k=0,1$. The pink hexagons are the flower centers. One middle block adds a flower and a gray-green connector. The small $1$ marks the first leg. Read the boundary word counterclockwise from this leg. [PDF p. 39](../Hexagonal_webs.pdf#page=39) · [native_kazhdan_lusztig_webs.pdf](../paper/figures/native_kazhdan_lusztig_webs.pdf) · [layout and annotations](../paper/main.tex#L3506)

**[Figure 35](paper.md#fig:strip-states)** Start at $*$ and follow one curved arrow for each middle block read as $(\mathrm{ABC})^3$. Multiply its weights. The downward arrow gives the terminal word carrying this coefficient in degree one. [PDF p. 40](../Hexagonal_webs.pdf#page=40) · [strip-two-states.tex](../paper/figures/strip-two-states.tex)

**[Figure 36](paper.md#fig:finite-prefix-web)** The prefix $P$ has three inputs below and twelve outputs above. For input $\mathrm{AAA}$ the labels above give its unique degree-zero output $S$. Four petals already meet the central hexagon. The join adds the other two. [PDF p. 41](../Hexagonal_webs.pdf#page=41) · [finite-prefix-web.tex](../paper/figures/finite-prefix-web.tex)

**[Figure 37](paper.md#fig:annular)** The near-Steinberg webs for $m=4,5,6$. They have $21$, $36$ and $59$ interior hexagons, respectively. Filled red dots mark flower centers. At open dots the petals meet again around the annulus. Red numbers give face sizes ([Appendix B](paper.md#app:faces)). [PDF p. 45](../Hexagonal_webs.pdf#page=45) · [annular-examples.pdf](../paper/figures/annular-examples.pdf)

**[Figure 38](paper.md#fig:annular-key)** Number the spokes clockwise modulo $2m-1$. From the hole out, add one unit at $r$ on the inner circles and at $-r$ on the outer circles for $r=m-1,\ldots,1$. The arc ends at $-1$ ($-2$ for odd $m$). [PDF p. 45](../Hexagonal_webs.pdf#page=45) · [annular-key.pdf](../paper/figures/annular-key.pdf)

**[Figure 39](paper.md#fig:annular-first-sweep)** The first forward sweep for $m=4$, on the annulus and cut open. The gold strand leaves the strip on the right and returns on the left, where $4+4=8$. [PDF p. 45](../Hexagonal_webs.pdf#page=45) · [annular-sweep-periods.pdf](../paper/figures/annular-sweep-periods.pdf)

**[Figure 40](paper.md#fig:charge-roundings)** The first free choice for $m=4$. The two blue entries interlace with the same neighbors. The right-hand choice forces a wrap from $6$ to $7$, of charge $9-6=3$. [PDF p. 47](../Hexagonal_webs.pdf#page=47) · [charge-roundings.tex](../paper/figures/charge-roundings.tex)

**[Figure 41](paper.md#fig:affine-band)** The staircase $\gamma$ (gray) and the band of new boxes for $m=4$, $h=2$. Boxes on one antidiagonal carry the same row-plus-column number and can be filled in any order. [PDF p. 48](../Hexagonal_webs.pdf#page=48) · [staircase-band.tex](../paper/figures/staircase-band.tex)

**[Figure 42](paper.md#fig:open-chain-cell)** One all-top cell. Bending the west inputs exposes $a^+,b^+,c^+$. The three east outputs are negative. Read each cut from bottom to top. The three colors on a cut range independently over $0,1,2$. The primed triple on the right becomes the input of the next cell. Sum over the six free legs, four above and two below. [PDF p. 54](../Hexagonal_webs.pdf#page=54) · [single-cell.tex](../paper/figures/single-cell.tex)

## Drawings inside the text

- [Three-flower comparison](../paper/figures/three-flowers-comparison.tex) compares the two possible positions of the second marked octagon in [§1C](paper.md#section-1C).
- [Arc basis](../paper/figures/arc-basis.tex) shows the three endomorphisms with zero, one and two dots in [§2B](paper.md#section-2B).
- [Six interface webs](../paper/figures/interface-webs.tex) give the states for the ordinary-chain double in [§CA](paper.md#section-CA).
- [Binary cut](../paper/figures/binary-cut.tex) and [four tight states](../paper/figures/binary-four-state-grid.tex) are read together in [§CD](paper.md#section-CD). The darts run through ports $1,2,3,4,4',3',2',1'$. The two red dots on the printed cut mark straight lower strands.
- [Binary example](../paper/figures/binary-thirteen-top-paths.pdf) shows the top contributions to the double for $n=13$ in [§CD](paper.md#section-CD).
- [Proof overview](../paper/figures/proof-overview.pdf) illustrates the six orientations and the disk, strip and annular constructions in [Appendix E](paper.md#app:plain-summary).
