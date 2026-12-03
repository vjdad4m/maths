# Lean reconstruction of dense eight-vertex DAGs

Every eight-vertex DAG with at least 25 arcs is determined up to
isomorphism by its vertex-deletion deck. The comparison digraph does
not need to be assumed acyclic or dense.

Lean first recognizes acyclicity and recovers the number of arcs from
the deck. In a topological ordering there are 28 possible arcs;
a graph with at least 25 arcs is represented by at most three missing
pairs. A sentinel stands for an unused slot, and permuting the
three slots changes nothing. Lean covers all 4,495 ordered-by-value
triples, including repetitions, representing 3,683 distinct forward
masks.

The checked reconstruction key is computed from each card's joint
in/outdegree labels and the labels at the endpoints of its arcs.
It is invariant under card isomorphisms and card reordering. The
proposed lookup and permutations may come from any program. For
all admitted triples, Lean checks the exact key, its decoded
representative, the permutation, and that the permutation preserves
every adjacency entry. No assumed fingerprint-collision bound is needed.

## Replay

From a matching built Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/dag-reconstruction
lake env python3 "$dir/check-eight-dense.py"
```

The runner validates the split archive's SHA-256, extracts the
certificate and replay sources, and invokes strict Lean replay without
running a search. The exported theorem is
`DagEightDense.reconstruct_eight_dense`, with only `propext`,
`Classical.choice`, and `Quot.sound`.

This is a full kernel check of the **at-least-25-arc subcase**. The
[order-eight diagnostic](DagEightDiagnostic.md) separately covers all
densities in C++, but that full enumeration has not been kernel-checked.
