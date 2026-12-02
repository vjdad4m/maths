# Normalized row 509: annihilation versus maximum degree

[Row 509](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L509) holds on every graph whose complement is disconnected, not just connected cographs. Across a split of the complement into two nonempty unions of components, all original edges are present. If the split sizes are (a,b) and maximum degree is (Delta), then both are at most (Delta), giving (|E|ge abge(n-Delta)Delta).

An annihilating subset (S) has degree sum at most (|E|). By handshaking its complement has degree sum at least (|E|), and at most ((n-|S|)Delta). Combining gives (|S|leDelta). This is the subset formulation of the sorted-degree threshold: the (k) lowest degrees have no larger sum than any size-(k) subset. The exact coefficient and all graph steps are Lean-checked.
