# Positive-semidefinite forcing proofs and counterexamples

Any ordinary zero-forcing set also PSD-forces the graph. The Lean proof
takes the union of the PSD rounds, shows it is closed under ordinary
forces, and uses finiteness to reach the whole graph in a single round.
On a tree, a colored vertex's distinct white neighbors cannot be in the
same white component: the unique-path property would be violated.
Thus every nonempty tree can PSD-force from one seed, and no empty seed
works. This proves **5356** and **5366**.

The existing 34-vertex capped cubic ladder has ordinary zero forcing
number at most 4 and connected zero forcing number at least 17. Its PSD
number is therefore at most 4. Its all-three degree sequence has
Havel–Hakimi residue 9. These facts refute **5397**, **5398**, and **5400**.

A four-clique with a pendant path, on 40 vertices, gives a different
set of counterexamples:

- Three seeds first color the fourth clique vertex and then force down
  the path, so the PSD number is at most 3.
- Maximum degree four gives sub-total domination at least 10 and
  restrained domination at least 8. This refutes **5401** and **5412**.
- A spaced independent set of 18 vertices gives clique cover number at
  least 18. The graph contains a triangle and is not bipartite, refuting
  **5402–5407**.
- Its 37 successive integer heights change by at most one on an edge.
  A sequence of (k) burning sources covers at most (k^2) heights,
  so the burning number is at least 7. The triangle refutes **5409–5411**.

All tests use the pinned catalogue's full premises; a compound conclusion
is disproved by falsifying at least one of its conjuncts.

Two related conclusions were sharpened separately. A connected cograph
has diameter at most two, and an outer-connected dominating set is
nonempty; this proves **5395**. For the six-diamond graph of **5336–5337**,
the outer-connected domination number is exactly 6 by the closed
neighborhood size bound, and an explicit three-color labeling has
weight 15, making its singleton three-rainbow domination number exactly
15 as well.
