# Eleven-vertex one-exit pieces

A planar triangle-free simple graph on eleven vertices with one degree-two vertex and ten degree-three vertices has exactly three isomorphism types:

1. Expand a vertex of the cube to a triangle and subdivide one of that triangle’s edges.
2. Subdivide a rung of the pentagonal prism.
3. Subdivide a ring edge of the pentagonal prism.

`ElevenComplete.lean` proves exhaustiveness, including the eleven-vertex pieces of the order `30m` and `30m+2` cubic edge-cover extremizers. `ElevenGeometry.lean` gives explicit independent-edge drawings of the three survivors and explicit Kuratowski subdivisions in all other candidates. `ElevenDistinct.lean` proves the three are pairwise nonisomorphic by examining short paths that avoid the port. The 23 candidates are exhaustive by anchored relabeling and a kernel-checked RUP refutation of the complement. The SAT checker is fed by a proof that each combinatorial hypothesis generates valid clauses. The principal theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

After the existing nine-port files and `ExtremalCycle32`, check `ElevenNormalize`, `ElevenSort`, `ElevenClassLogic`, `ElevenInputs`, `ElevenCert0Block0` through `ElevenCert0Block11`, `ElevenCert0CompactData`, `ElevenCert0Compact0` through `ElevenCert0Compact6`, `ElevenCert0CompactFinal`, `ElevenCert1`, `ElevenCert2`, `ElevenGeometry`, `ElevenDistinct`, then `ElevenComplete`.
