# Normalized row 1142: edge cover versus Havel–Hakimi residue

[Row 1142](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1142) fails on a connected triangle-free cubic graph with 24 vertices. Start with two copies of $K_{3,3}$ and one cube. Subdivide one edge in each and join the three new ports to one new central vertex. The three odd branches have orders 7, 7 and 9. No edge belongs to two branches, so any edge cover uses at least 4, 4 and 5 edges incident with them respectively. An explicit cover attains 13, including the hub.

For any cubic degree sequence of length $4k$, sorted Havel–Hakimi takes $k$ steps of degree 3, then $k$ of degree 2, then $k$ of degree 1, leaving exactly $k$ zero entries. `CubicResidue.lean` checks this genuine largest-first trace for every $k$, and proves that neither the choices among tied entries nor the replay can change the residue. Here the residue is six, so $13>2\cdot6$.

Keep this directory and pinned Mathlib on `LEAN_PATH`, then build `CubicResidue.lean` to `CubicResidue.olean` and check `EdgeCoverResidue.lean`. All final facts pass strict Lean 4.33.1 with only standard axioms.

## Exact unbounded gap

The same row fails by an arbitrarily large amount within connected cubic triangle-free graphs. Make a circular two-rail ladder from $t$ identical two-column boards, with $t$ positive and even. Subdivide one top rail edge in every board to produce $t$ ports. Each port gets its own hub, and each hub gets two private seven-vertex subdivided $K_{3,3}$ branches. The graph has $20t$ vertices and residue $5t$.

Each of the $2t$ odd branches needs four distinct incident cover edges. None of those edges can cover a ladder vertex. The ladder including its ports has $5t$ vertices and needs another $5t/2$ edges. A cover with exactly this size uses four private edges per branch (including hub-port-of-branch edges), then alternates two within-board ladder edges and one top rail link per pair of neighboring boards. The edge cover is exactly $10t+t/2$, so the excess over twice the residue is $t/2$.

Lean checks throughout that the boards and inter-board links build a connected triangle-free cubic graph and proves both exact quantities. To replay `CubicCoverRing.lean`, also compile [MatchingTotal.lean](../autographforge-604/MatchingTotal.lean) into its corresponding module. All printed declarations use only standard axioms.

## Sharp replacement for the failed inequality

For a connected triangle-free cubic graph on $n=4r$ vertices, the girth-four case of [Henning, Löwenstein and Rautenbach, *Independent sets and matchings in subcubic graphs*](https://www.sciencedirect.com/science/article/pii/S0012365X12001094) gives $24\nu+2\geq 11n$, where $\nu$ is the maximum matching size. Extending a matching with one incident edge for each unmatched vertex gives an edge cover of size at most $n-\nu$. Thus the minimum edge-cover size is at most $\lfloor 13r/6\rfloor$ (the integer rounding follows from $24(n-\nu)\leq 52r+2$). The 24-vertex graph above attains equality, so $13/6$ cannot be reduced.

`SharpCoverTranslation.lean` checks the matching-to-cover construction and the exact integer rounding. Its published matching bound is an explicit hypothesis, not a theorem re-proved in Lean in this module.

## Equality at every positive multiple of 24

`SharpCubicCover.lean` checks connected triangle-free cubic equality examples at orders $24m$ for every $m\ge1$, with residue $6m$ and minimum edge-cover size exactly $13m$. For $k=m-1$ start with a path of $k$ centers alternating with $k+1$ supports; add one extra support adjacent to each center. Attach a subdivision of the cube to the first path support, a seven-vertex subdivision of $K_{3,3}$ at each path endpoint (both at the sole support when $k=0$), one further seven-vertex branch to each nonfirst path support, and two to every extra support. The branches attach only at the newly subdivided vertex.

Each center needs a cover edge, each seven-vertex branch needs four, and the nine-vertex branch needs five. No edge can satisfy two of those requirements. The lower count is $k+4(3k+2)+5=13m$. An explicit cover achieves this: take every branch attachment edge and match its other vertices internally, then select one edge per center. The covering construction, the lower count, the graph properties and the exact residue all pass strict Lean 4.33.1 with only standard axioms. Replay after building `MatchingTotal.lean` and `CubicResidue.lean`.

## Full Lean proof of the universal upper bound

`CubicSharpUniversal.lean` proves the matching bound $24\nu+2\geq 11n$ for every connected triangle-free cubic graph, using Mathlib's Tutte theorem, without assuming the published inequality. The minimum edge-cover size is consequently at most $\lfloor(13n+2)/24\rfloor$ at every order, or $\lfloor13r/6\rfloor$ when $n=4r$. The equality family above shows that the constant is sharp.

For a deleted set $S$, write $d=o(G-S)-|S|$, with $a$ odd components joined by exactly one cut edge. Counting the cut gives $3d\leq2a$; contracting the components and keeping the deleted vertices separate gives $d\leq |S|+1$. Every one-edge odd component needs at least seven vertices: it has exactly one internal degree-two vertex; there are adjacent degree-three vertices whose neighborhoods are disjoint by triangle-freeness. Counting component sizes gives $n\geq12d-2$. Add $2\lfloor(n+2)/24\rfloor$ universal vertices. The padded graph satisfies Tutte's condition by parity when all new vertices are deleted, and by connectivity otherwise. A perfect matching there leaves at most that many old vertices matched to new ones. Restricting to old vertices and extending the matching gives the claimed cover.

Build `MatchingTotal.lean`, `CubicResidue.lean`, `SharpCoverTranslation.lean`, `CubicCutQuotient.lean`, `CubicLocalCut.lean`, `CubicOddDeficiency.lean`, and `TuttePadding.lean` before checking `CubicSharpUniversal.lean`. The final bounds use only standard Lean axioms.

## All cubic orders and the parity improvement

The greedy replay also handles $n\equiv2\pmod4$ now. After the bulk degree-three removals there are two degree-three entries; the mixed step with selected degrees $3,2,2$ leaves one degree-two residue class of size two after the bulk degree-two removals. The mixed degree-two step takes degrees $2,1$ and creates one extra zero. Thus in either parity class the exact residue is $r=\lceil n/4\rceil$. With that definition, the upper bound is $\lfloor13r/6\rfloor$ at orders divisible by four and $\lfloor13r/6\rfloor-1$ otherwise. Both the actual sorted replay and this sharper second-parity bound pass strict Lean.

## The exact extremal value at every order

`AllOrders.lean` completes the extremal function: for **every even $n\ge6$** there is a connected, triangle-free cubic graph whose minimum edge cover is exactly $\lfloor(13n+2)/24\rfloor$. The witness includes the graph, its order, connectivity, cubic degrees, absence of triangles, an attaining cover, and a lower bound for every cover. Orders less than 22 use $K_{3,3}$ at 6 and ordinary prisms at the other even orders.

For $n\ge22$, write $n=24k+22+2j$ with $0\le j\le11$. In the support tree above use $3k+2$ seven-vertex subdivided $K_{3,3}$ branches, plus one branch of order $7+2j$. The latter is another subdivided $K_{3,3}$ if $j=0$ and a subdivided prism otherwise. The count of edges touching private marked regions forces at least $k+4(3k+2)+(4+j)=13k+12+j$ cover edges. The universal Lean theorem gives a cover at that size, since it is exactly $\lfloor(13n+2)/24\rfloor$.

`AttachmentKit.lean` and `CubicGraft.lean` formalize the construction for arbitrary suitable pointed branches, including the general lower count, so graph properties are not checked separately for each global order. `PortablePrisms.lean` and `SmallCubic.lean` supply the finite branch and small-order libraries; their local adjacency, degrees and parent certificates are kernel-checked. Build these four modules and the earlier universal theorem before checking `AllOrders.lean`. The final theorem uses only standard axioms.

## Planar refinement

`PlanarWitness28.lean` checks a **planar** 28-vertex counterexample to the original row: three subdivided cubes joined to one hub. Its edge cover is exactly 15, with Havel–Hakimi residue 7. The certificate checks all 42 edges and the separation of their **entire real segments**, not merely graph adjacency or a grid of sample points.

The sharper upper bound holds for every connected triangle-free cubic graph containing no induced copy of the specific one-edge subdivision of $K_{3,3}$:
[
\gamma_e(G)\le n/2+\lfloor (n+2)/30\rfloor.
]
`PlanarCutBound.lean` checks the result with this explicit hypothesis. Any set of seven vertices with a one-edge boundary induces six degree-three vertices and one degree-two vertex. Choose two adjacent degree-three vertices; their disjoint neighborhoods cover six vertices. After labeling them and the remaining vertex, only eight possible adjacencies are undecided. The kernel checks all 256 combinations and confirms that every eligible one is the subdivision of $K_{3,3}$. Thus the odd one-edge blocks each have at least nine vertices under the exclusion hypothesis. The same cut, contraction and Tutte argument now uses $n\ge15d-2$.

The geometric exclusion is now proved in Lean. `PlanarTheorem.lean` applies the bound to any straight-line drawing in which edges with no shared vertex are disjoint. The proof perturbs the drawing to general position, derives necessary orientation constraints, and uses 1,533 reverse-unit-propagation steps to refute them for the seven-vertex subdivision. `RupData.lean` is untrusted certificate data; `RupLite.lean`, the six check modules and `RupAggregation.lean` check it in the Lean kernel. No solver, native evaluation, or external planarity theorem is trusted. The main theorem and the attaining 28-vertex example use only standard Lean axioms.

### Sharp at every even order from 8

`PlanarAllOrders.exact_at_every_even_order` supplies an attaining graph with an actual straight-line drawing for **every even** $n\ge8$. Vertices have distinct positions; edges with no shared vertex are disjoint; no vertex belongs to a nonincident edge; and edges incident to a common vertex meet only there. Both the exact upper and lower bounds use standard Lean axioms.

For $8\le n<28$ use an ordinary prism. Otherwise write $n=30k+28+2j$ with $0\le j\le14$. Use the same support tree as the universal construction, now with $3k+2$ subdivided cube branches and one subdivided prism of order $9+2j$. The cover lower bound is $16k+15+j$, matching the planar upper bound.

The nine `DrawnPrisms` modules certify 25 local diagrams by exact integer orientation checks. `GraftDrawing.lean` puts the branch diagrams into separate slots above or below the spine, proving no independent edges cross for an arbitrary number of branches. `PlanarPerturbation.lean` and `ProperDrawing.lean` turn this into a proper geometric drawing. For replay, build the existing all-orders and planar upper-bound files first, then the new geometry, drawing helpers and prism modules before checking `PlanarAllOrders.lean`.

### Bound in terms of bridges

A connected cubic graph with $b$ bridges has an edge cover of size at most $n/2+\lfloor b/3\rfloor$, without requiring planarity or triangle-freeness. The equivalent matching result is known from Chartrand, Kapoor, Lesniak and Schuster, *Near 1-factors in graphs* (1984); see [Theorem E and reference 2 in Chartrand et al.](https://doi.org/10.1017/S0004972700003737). Here the Lean proof assigns each odd one-edge component of a Tutte cut to a distinct bridge, bounds the deficiency by parity, and converts the resulting matching into an edge cover. `CubicSharpUniversal.cover_bound_by_bridges` uses only standard axioms.

## Equality at order `30m−2`

[The checked structural characterization](EXTREMAL.md) gives necessary and sufficient conditions for attaining the sharp planar edge-cover bound at the first order where each new defect is possible.

[At the next even order](EXTREMAL-30.md), a second, unicyclic separator profile is possible; the two profiles characterize equality at order `30m`.
