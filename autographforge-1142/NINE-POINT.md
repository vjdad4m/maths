# The nine-vertex extremal pieces are subdivided cubes

Every triangle-free graph with a straight-line planar drawing on nine vertices, one vertex of degree two, and all other vertices of degree three is isomorphic to the cube with one edge subdivided. In particular every nine-vertex component in the [sharp equality theorem](EXTREMAL.md) is such a cube, and its unique edge to the separator meets the subdivision vertex.

Lean checks two independent parts.

1. **Four combinatorial types.** Place the degree-two vertex at label 8, its two neighbors at 0 and 1, and normalize their other two neighbors by the size of their intersection. Three explicit reverse unit propagation (RUP) certificates, with 54, 44 and 48 actions, verify that all remaining labelings are among four types. Each input clause has a proved mathematical meaning: exact degree, absent triangle, a fixed label, or exclusion of an explicitly isomorphic relabeling. The solver supplied these small data tables; Lean checks each action in the kernel.
2. **Only one planar type.** Each of the other three types contains a subdivision of K₃,₃. The elementary crossing-parity argument in `ParitySegments` and `ParityOrder` makes every vertex have a distinct horizontal coordinate by a shear. For each disjoint pair of edges, the vertical-order terms have a parity identity. Its sum over independent paths of the displayed subdivision cancels every height term and leaves three complementary pairs of order comparisons, whose sum is 1 modulo 2. Thus no such straight-line drawing exists. This part uses no SAT solver.

Start at [NinePortComplete.lean](NinePortComplete.lean): `finite_classification`, `nine_planar_cube`, and `extremal_piece_is_cube` all audit to the standard Lean axioms only.
