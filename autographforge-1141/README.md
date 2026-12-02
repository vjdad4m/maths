# Normalized row 1141: total versus ordinary zero forcing in cubic graphs

[Row 1141](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1141) fails even in connected cubic bipartite graphs. Arrange $2t$ copies of $K_{2,3}$ in a ring. Alternate two-edge links between one pair of neighboring blocks and one-edge links to the next pair of blocks. The degree-two vertices of each block serve as the link ports, making the final graph cubic and bipartite.

For every $t\ge2$, the graph has $10t$ vertices and exactly
`Z = 3t + 2` and `F_t = 4t + 1`. The gap is exactly $t-1$. The first member has 20 vertices and gives $8<9$.

* **Ordinary forcing:** the integral graph construction comes with a seed set of size $3t+2$. For the reverse inequality use a binary code with $3t+2$ free bits. Its restriction to any forcing set is injective: the parity relation at a force determines the single unknown coordinate from the already known coordinates. A proper 3-coloring of the block cycle assigns three nonzero linear forms on two shared bits so the construction works for either parity of $t$.
* **Total forcing:** one twin and one port are needed in every block. With exactly those choices the initial set is trapped in a proper forcing-closed set: add the second twin precisely in blocks where the chosen port is paired to another chosen port. Conversely, choose one twin and a matched port in each block plus one extra port to start propagation. This gives a total forcing set of size $4t+1$.

With Mathlib on `LEAN_PATH`, change to this directory, add it to `LEAN_PATH`, and run in order:

```sh
lean -DwarningAsError=true -o TwinRing.olean TwinRing.lean
lean -DwarningAsError=true -o TwinRingExact.olean TwinRingExact.lean
lean -DwarningAsError=true TwinRingTotalExact.lean
```

All printed declarations pass strict Lean 4.33.1 with only the standard axioms.
