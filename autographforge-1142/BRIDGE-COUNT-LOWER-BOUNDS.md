# Exact minimum order for a prescribed number of internal bridges

Let (A) be an induced piece in a finite cubic triangle-free graph, with exactly one edge leaving it. If (A) contains at least (k) distinct internal bridges, then

[
|A|ge
egin{cases}
9+5k+(kmod 2), & 	ext{if the graph is planar},\
7+4k+2(kmod 2), & 	ext{without planarity}.
end{cases}
]

The piece need not be connected. In particular, three internal bridges require at least 25 vertices in the planar case and at least 21 without planarity.

## Proof idea

For a nonempty region with (d>0) edges leaving it, use the potential (|A|+4d) with planarity and (|A|+3d) without planarity. Regions with one exit need at least 9 vertices with planarity and at least 7 without; two exits require at least 6. Cutting at a marked bridge partitions the other marked bridges and adds exactly two to the total number of exits. Induction over the marked bridges gives the linear bounds. Parity gives the planar correction; in the unrestricted case the inductive potential retains an additional two when the sum of the exit count and marked bridge count is even.

[BridgeCountWeight.lean](BridgeCountWeight.lean) contains the Lean proof. These are lower bounds; sharpness for every (k) is not part of this theorem.


## Constructions attaining the bounds

[BridgeCountSharp.lean](BridgeCountSharp.lean) gives connected cubic triangle-free ambient graphs with a one-exit piece of the stated minimum size, for every number of bridges. Begin with a subdivided cube (planar, nine vertices) or subdivided \(K_{3,3}\) (unrestricted, seven vertices) if the required count is even. For an odd count, begin with the verified one-bridge minimum piece (fifteen or thirteen vertices). A new degree-two root joins the current piece to another minimum zero-bridge leaf. Each such step adds exactly two certified internal bridges and ten or eight vertices. Joining the final port to one external copy of the small leaf closes the graph without adding an internal bridge. The planar construction is proved using disjoint drawing boxes, and the lower bound excludes any further internal bridges in the exhibited minimum-size piece.

## What a minimum-size piece looks like

[BridgeCellComponents.lean](BridgeCellComponents.lean) proves that a minimum-size piece is connected. Removing all (k) internal bridges leaves (k+1) connected components. Every component is one of:

- A one-exit piece, necessarily the edge-subdivided cube in the planar case or the edge-subdivided (K_{3,3}) without planarity.
- A two-exit piece, necessarily (K_{3,3}) minus one edge. This occurs exactly once for odd (k), and never for even (k).
- A single vertex with three exits.

The theorem identifies the cells as the actual connected components after deletion, not just a partition with these sizes.
