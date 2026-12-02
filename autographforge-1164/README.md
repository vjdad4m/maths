# Power domination versus graph burning in planar cubic graphs

[Normalized row 1164](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1164) asserts that a nontrivial cubic triangle-free graph has power domination number at most twice its burning number minus four.

The Lean counterexample is **connected, planar, cubic, and triangle-free**. It has **1,222 vertices**, needs **at least 51** power-domination seeds, and can burn legally in **at most 23** rounds. In fact no fixed constant times the burning number can bound power domination on this class.

The family with parameter `k` has `72k+70` vertices. Its `3k+3` separate attachments each contain a pair of nonport false twins, so each attachment must receive a seed. Taking `k=r²`, centers spaced along the spine give a cover in at most `3r+11` rounds. The geometric proof combines checked integer drawings of the attachments and straight-line placement of the spine. Each attachment is a K₂,₃ shell with two subdivided cubes connected by bridges; the shell has one port to the spine.

`BurningLegalization` proves that every distance-ball cover on a connected graph can be made into a legal ignition schedule without extra rounds, and that the resulting two minima agree. The earlier [planar claw-free family](../autographforge-546) inherits the same legal-schedule conclusion.

Replay with Lean 4.33.1 and the same Mathlib snapshot as [row 1142](../autographforge-1142): that folder supplies `CubicGraft`, `GraftDrawing`, and `ProperDrawing`. `PowerBurn` is in [the ranked burning study](../autographforge-ranked-power-burning), `BurningUpper` in [row 39](../autographforge-39), and `BurningLegalization` in [row 546](../autographforge-546). Build the new files in order: `GraftForts`, `GraftBurning`, `PlanarTwinKit`, `PlanarCubicBurning`. All final statements audit to standard Lean axioms only.
