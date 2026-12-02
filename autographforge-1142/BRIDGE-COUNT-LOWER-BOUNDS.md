# Lower bounds from the number of internal bridges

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
