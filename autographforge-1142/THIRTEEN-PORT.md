# The exact thirteen-vertex planar one-exit classification

There are exactly **eleven isomorphism types** of planar triangle-free simple graphs on thirteen vertices with one degree-two vertex (the port) and degree three at every other vertex. The theorem uses the independent-edge straight-line drawing predicate. The eleven models are connected, and all occur as one-exit induced pieces in connected planar triangle-free cubic graphs of order `30m+2` whose minimum edge-cover number is `16m+1`, for every `m≥1`.

## Main checked theorems

- [`ThirteenComplete.lean`](ThirteenComplete.lean): `thirteen_planar_classification` and `thirteen_planar_exact_models` prove exhaustion and uniqueness up to isomorphism.
- [`ThirteenConsequences.lean`](ThirteenConsequences.lean): every graph in the class is Hamiltonian and has a perfect matching after any individual vertex is deleted. The matching is represented by a fixed-point-free involution along edges on the surviving vertices.
- [`ThirteenModels.lean`](ThirteenModels.lean), [`ThirteenDrawings.lean`](ThirteenDrawings.lean), and [`ThirteenDistinct.lean`](ThirteenDistinct.lean) check the witnesses, integer-coordinate drawings, and pairwise nonisomorphism. The port’s two neighbors have zero, one, or two other neighbors in common in 6, 4, and 1 of the models respectively.
- [`ThirteenGrafts.lean`](ThirteenGrafts.lean) verifies the extremal embeddings. [`ThirteenSuppression.lean`](ThirteenSuppression.lean) checks that the models reduce to exactly five cubic cores when their ports are suppressed.

## Exhaustiveness certificate

Normalization fixes the port and sorts the remaining labels into three profiles, with 0, 1, or 2 shared neighbors of the port’s two neighbors. Each profile is expressed by 45 Boolean adjacency variables. The certificate accounts for 1,211, 769, and 535 labeled boards, and checks 8,260, 5,545, and 4,840 derived clauses respectively. Every blocked board has a Lean-checked relabeling to a catalog entry; the verified RUP contradiction rules out any missing board. The 152 excluded catalog entries each contain an explicit, checked subdivision of K₃,₃.

The external enumeration and SAT search are not trusted as proofs. Lean checks the graph-origin clauses, RUP implications, relabelings, geometric witness certificates, and final theorem. Audited main theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. Toolchain: Lean 4.33.1.

See also the [separate 15-vertex result](FIFTEEN-BRIDGE.md), where an internal bridge becomes possible.
