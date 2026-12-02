# Normalized row 500: outer-connected domination of cographs

[Row 500](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L500) holds. A connected nontrivial cograph without a universal vertex has outer-connected domination number exactly two: choose one vertex from each side of a join decomposition, leaving both sides nonempty. The graph has an independent pair. If a universal vertex exists, take a maximum independent set avoiding it. That set dominates and the remaining graph is connected through the universal vertex.

An exact statement applies to **any** nontrivial graph with a universal vertex \(u\). If \(H=G-u\), and \(M\) is the order of its largest connected component, the outer-connected domination number is \(\min(\gamma(H), |V(G)|-M)\). If the dominating set avoids \(u\), only ordinary domination in \(H\) is needed; if it includes \(u\), the cheapest choice leaves a largest connected component. The Lean theorem uses the equivalent largest connected induced subset formulation. All results pass strict Lean 4.33.1.

See also the [annihilation bound from the same complement decomposition](../autographforge-509).
