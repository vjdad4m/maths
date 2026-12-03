# The exact seven-arc case of order-eight DAG reconstruction

Every acyclic digraph on eight vertices with exactly seven arcs is
determined up to isomorphism by its vertex-deletion deck. The comparison
digraph need not be assumed acyclic. The deck determines the arc count,
recognizes acyclicity, and, for disconnected digraphs, reconstructs the
multiset of weak components.

A weakly connected seven-arc digraph on eight vertices has an underlying
tree. Rooted parent orderings encode its tree skeleton. Lean checks the
reduction from the 5,040 earlier-parent arrays to the listed skeletons,
and all 2,944 orientation codes of those skeletons. Each orientation
certificate checks its deck key and an isomorphism to a decoded
representative, so the certificate generator is not trusted.

From a matching built Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/dag-reconstruction
lake env python3 "$dir/check-eight-tree.py"
```

The exported theorem is `DagEightTree.reconstruct_eight_seven`.
This covers one arc count, not the unrestricted order-eight problem.

Together with the [sparser theorem](DagSparseArcReconstruct.md), this
settles Lean coverage through seven arcs. [McKay's prior computation](DagEightPriorWork.md)
covers the entire order-eight class mathematically; this is an independent
formal replay.
