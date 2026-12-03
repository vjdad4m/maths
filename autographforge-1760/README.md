# AutoGraphForge 1762: diameter versus outer-connected domination

**Refuted.** [Normalized row 1762](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1762) proposes `diam(G) ≤ γ_oc(G) + 2` for nontrivial triangle-free graphs. The example below is connected; its diameter is at least 11 and its outer-connected domination number is exactly 8. This uses the [GraphCalc definition](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/domination.html) of a dominating set whose induced complement is connected.

## A family with an unbounded gap

For `k ≥ 2`, take a path on `3k` vertices and group them into consecutive blocks `(Lᵢ,Mᵢ,Rᵢ)`. Add two vertices in each block: `Aᵢ` adjacent to `Lᵢ,Rᵢ`, and `Bᵢ` adjacent only to `Mᵢ`. The path is precisely the complement of the `2k` added vertices, so these vertices form an outer-connected dominating set. Each of their closed neighborhoods is disjoint from the other added vertices' closed neighborhoods, so **any** dominating set has at least `2k` vertices. Consequently `γ_oc(Gₖ) = 2k`.

Every edge changes the following integer label by at most one. Label the path successively from 1 to `3k`, give `Aᵢ` the label of `Mᵢ`, give `B₀` label 1, and give each other `Bᵢ` one more than the label of `Mᵢ`. The first and last pendant vertices are therefore at distance at least `3k−1`. Thus `diam(Gₖ) − γ_oc(Gₖ) ≥ k−1`. In particular, `k=4` gives a 20-vertex counterexample.

Lean: [construction, exact domination number and distance lower bound](OuterDiameterChain.lean). The audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

**Stronger replacement:** [The exact extremal diameter at fixed outer-connected domination number](SHARP-DIAMETER.md) is `2γ_oc−1`, with both the universal inequality and equality for every positive `γ_oc` now checked in Lean.
