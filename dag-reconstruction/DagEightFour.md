# The exact 24-arc case of order-eight DAG reconstruction

Every acyclic digraph on eight vertices with exactly 24 arcs is
determined up to isomorphism by its vertex-deletion deck. The comparison
digraph is arbitrary. Lean recovers its arc count and acyclicity from
the deck.

There are 28 possible arcs in a topological ordering. Thus the exact
24-arc case consists of the 20,475 increasing quadruples of missing
arc indices. For each quadruple Lean checks the deck-invariant key,
its decoded representative, and a permutation preserving every
adjacency bit. Lean also checks that the quadruples cover the entire
case. The generator and its collision searches are not trusted.

From a matching built Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/dag-reconstruction
lake env python3 "$dir/check-eight-four.py"
```

The runner validates the split archive's SHA-256 and replays its sources.
The exported theorem is `DagEightFour.reconstruct_eight_twenty_four`.
Together with [the at-least-25-arc theorem](DagEightDense.md), this gives
reconstruction for all eight-vertex DAGs with at least 24 arcs.
