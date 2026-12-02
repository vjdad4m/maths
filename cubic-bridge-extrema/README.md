# Exact bridge counts at the first extremal cubic orders

Every connected planar cubic triangle-free graph on 30m−2 vertices whose minimum edge-cover number attains 16m−1 has **exactly 6m−3 bridges**. Without planarity, the parallel theorem holds at order 24m−2 and edge-cover number 13m−1, with the same exact bridge count.

The extremal separator is independent, its contraction quotient is a tree, and every component of its deletion is a singleton or has one exit. A quotient bridge lifts to an original bridge because there is only one original edge between the relevant quotient vertices: any alternative original walk would project to a quotient walk avoiding that bridge. Conversely, edges entirely inside the components are not bridges. Singletons contain no edges; the other pieces are the edge-subdivided cube in the planar case and edge-subdivided K₃,₃ in the unrestricted case. Explicit bypass walks prove that every edge of each of these pieces is on a cycle. Thus the bridges are precisely the edges incident with the independent separator, which has 2m−1 vertices of degree three.

Build `QuotientBridges`, `PieceBypass`, and `ExtremalBridgeCounts` in order with Lean 4.33.1. Dependencies are the [planar edge-cover toolkit](../autographforge-1142) and the [unrestricted cubic classification](../cubic-edge-cover-extrema). All audited theorems use only standard Lean axioms.
