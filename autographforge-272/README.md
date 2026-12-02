# AutoGraphForge normalized row 272: Slater versus radius on chordal claw-free graphs

**Disproved.** [Normalized row 272](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L272) asserts that Slater number is at most radius on nontrivial chordal claw-free graphs. For every odd m=2k+3, start with a clique on m core vertices, and attach a private m-vertex clique to each core vertex, joined to that core vertex alone. The resulting connected graph is chordal and claw-free; its radius is exactly 2, while its Slater number is exactly k+2. The case k=1 gives 30 vertices, Slater 3 and radius 2. Hence no function of radius bounds Slater on this class.

The formalization includes the chordality proof by excluding induced cycles of length at least four, and the exact degree-sum criterion for the Slater value. Independently replayed in strict Lean 4.33.1 with only the standard axioms.
