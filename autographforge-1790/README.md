# AutoGraphForge 1792: triameter of chordal regular graphs

**Confirmed on GraphCalc's triameter domain.** Any connected, regular chordal graph is complete. Its pairwise distances are at most one, giving triameter at most three. The triangle attains three.

Take a simplicial vertex, supplied by the chordal elimination theorem. Its closed neighborhood is a clique. Every vertex in that clique has the same degree as the simplicial vertex, so no vertex in the clique has a neighbor outside it. Connectedness forces the clique to be the full graph.

The catalogue omits connectedness; GraphCalc does not define finite triameter on disconnected graphs. This is a machine-checked confirmation of the finite-domain statement, not a new structural result.

[Lean](RegularChordalComplete.lean) · [Sources](sources.md)
