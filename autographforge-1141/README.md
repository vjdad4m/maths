# Normalized row 1141: total versus ordinary zero forcing in cubic graphs

[Row 1141](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1141) fails by an unbounded amount even in connected cubic bipartite graphs. Arrange $2t$ copies of $K_{2,3}$ in a ring. Alternate two-edge links between one pair of neighboring blocks and one-edge links to the next pair of blocks. The degree-two vertices of each block serve as the link ports, making the final graph cubic and bipartite.

Every forcing set hits the pair of twins in each block. Total forcing also needs a port in each block. Hence total zero forcing is at least $4t$. For ordinary zero forcing, there is a starting set of size $3t+2$: one center in every block, one extra port per double-linked pair, and two initial seeds to start propagation. On $10t$ vertices the gap is at least $t-2$. In particular $t=3$ gives a 30-vertex counterexample.

The actual graph properties and forcing bounds pass strict Lean 4.33.1, with only the standard axioms.
