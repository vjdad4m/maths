# The 23-arc case with at least two sources and two sinks

Every eight-vertex DAG having exactly 23 arcs, at least two sources and
at least two sinks is determined up to isomorphism by its full
vertex-deletion deck. The comparison digraph may be arbitrary; Lean
recovers its acyclicity, arc count, and degree profiles from the deck.

There are exactly five missing arcs in a forward numbering. Two chosen
sinks eliminate all forward arcs leaving them, and two chosen sources
eliminate all forward arcs entering them. Lean proves there are only
16 feasible placements of the chosen indices under the five-missing-arc
budget. The generated obligations range over 3,224 distinct forward
masks (3,328 possibly overlapping shape obligations). For each, Lean
checks its measured key and a permutation preserving every adjacency
bit to a single decoded representative. Neither the generation heuristic
nor an assumed bound on fingerprint collisions is used as an axiom.

Replay from the matching built Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/dag-reconstruction
lake env python3 "$dir/check-eight-two-extrema.py"
```

The exported theorem is
`DagEightTwoExtrema.reconstruct_eight_twenty_three_two_extrema`.

Together with the [three-source or three-sink proof](DagEightThreeSinks.md),
the only 23-arc source/sink count pairs not covered by these two
independent replays are (1,1), (1,2), and (2,1). The full order-eight
result is already known from [McKay's computational classification](DagEightPriorWork.md);
this directory is building independent Lean verification.
