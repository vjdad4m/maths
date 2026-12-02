# Ten-vertex planar cores with two distinct ports

A core here is a triangle-free simple graph on ten vertices. Exactly two designated vertices have degree 2, and the other eight have degree 3. The degree-2 vertices mark the two external attachments, whose order can matter.

The checked census in [TenPortComplete.lean](TenPortComplete.lean) puts every planar core into a list of ten explicit graphs. Each graph in the list has an explicit integer drawing. [TenPortRooted.lean](TenPortRooted.lean) turns this into a list of eleven ordered-port representatives: nine bodies have an explicit port-swapping automorphism; both orientations of the remaining body are retained.

The proof normalizes the two ports and their neighbors, then sorts the free labels. There are four profiles according to whether the ports are adjacent, or nonadjacent with two, one, or no common neighbors. The kernel checks 112 finite board words (25, 6, 10, and 71), their explicit relabelings, and the four resolution certificates with 1,362 verified graph-derived clauses and 5,244 pure RUP steps. Explicit subdivisions of (K_{3,3}) exclude the eighteen other body templates from planarity.

The case where both attachments use the same vertex is separate. [TenCommonPortModel.lean](TenCommonPortModel.lean) proves that it is a subdivided cube with a new leaf attached to its subdividing vertex.
