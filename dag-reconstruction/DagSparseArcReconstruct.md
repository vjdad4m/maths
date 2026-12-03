# Reconstruction below the spanning-tree arc count

A digraph on \(n\ge3\) vertices with at most \(n-2\) non-loop arcs is
reconstructible from its vertex-deletion deck. Its underlying simple
graph has at most as many edges as the digraph has non-loop arcs, so it
cannot be connected. The previously checked disconnected reconstruction
theorem then applies, with no restriction on the comparison digraph.
For [MO-105613](https://mathoverflow.net/questions/105613), this covers
every eight-vertex DAG with at most six arcs.

The equality boundary admits a different useful reduction: a connected
loopless digraph with exactly \(n-1\) arcs can be numbered with one
parent for every vertex other than zero. A distance ordering gives a
neighbor of smaller number for each non-root vertex. Choosing one such
arc per vertex already accounts for all \(n-1\) arcs. The modules
[DagTreeParentOrdering](DagTreeParentOrdering.lean) and
[DagTreeParentEncoding](DagTreeParentEncoding.lean) check this reduction.
It does not by itself prove reconstruction for the equality boundary.

All the stated Lean results use only standard axioms.
