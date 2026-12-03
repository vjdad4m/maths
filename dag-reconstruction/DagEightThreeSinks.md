# The 23-arc case with three sources or sinks

Every eight-vertex DAG having exactly 23 arcs and at least three sinks or
at least three sources is reconstructible from its full vertex-deletion
deck. The comparison digraph need not be assumed acyclic. The deck
recovers the arc count and the degree profiles used to recognize the case.

In a topological ordering there are 28 possible arcs and exactly five
are missing. If three indices are sinks, all forward arcs leaving those
indices must be missing. Only four triples of sink indices can fit that
budget. The four families yield 326 distinct forward masks, and Lean
checks a canonical representative and adjacency-preserving permutation
for every one. Reversing all arcs gives the three-source case.

Replay from the matching built Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/dag-reconstruction
lake env python3 "$dir/check-eight-three-sinks.py"
```

The exported theorems are
`DagEightThreeSinks.reconstruct_eight_twenty_three_three_sinks` and
`DagEightThreeSinks.reconstruct_eight_twenty_three_three_sources`, using
only the standard Lean axioms. [Prior computational coverage](DagEightPriorWork.md)
already implies the unrestricted order-eight result mathematically.
