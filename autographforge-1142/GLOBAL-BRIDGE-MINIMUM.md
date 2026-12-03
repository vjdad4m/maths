# Sharp minimum order for cubic triangle-free graphs with bridges

The least possible order of a finite connected simple cubic triangle-free graph with exactly `b` bridges is:

| Class | No bridges | Positive count `b=k+1` |
| --- | --- | --- |
| Planar | 8 (the cube attains it) | `18 + 5k + (k mod 2)` |
| Without a planarity requirement | 6 (attained by `K₃,₃`) | `14 + 4k + 2(k mod 2)` |

For example, the planar minima for one through six bridges are 18, 24, 28, 34, 38, and 44. Without planarity they are 14, 20, 22, 28, 30, and 36.

The lower bounds apply even to disconnected graphs and to any finite selection of `b` distinct bridges. Cutting one of the selected bridges creates two one-exit regions. If the remaining selected bridges divide into counts `i` and `j`, then `i+j=k`. Applying the sharp one-exit bounds to both regions gives the displayed minimum, using `(i mod 2)+(j mod 2) ≥ (k mod 2)`.

For equality, join an extremal one-exit region with `k` internal bridges to a smallest one-exit region with no internal bridges: the edge-subdivided cube in the planar class or edge-subdivided `K₃,₃` without planarity. Each internal bridge remains a bridge because the region has only one exit; the connector is one additional bridge. The strictly increasing global lower bound rules out any uncounted extra bridges in the constructed graph.

For zero bridges, any nonempty cubic triangle-free graph has at least six vertices because the neighborhoods of adjacent vertices are disjoint triples. At order six they exhaust the graph and force `K₃,₃`, which has no planar drawing. Evenness then raises the planar minimum to eight. The two explicit examples are verified to contain no bridges.

## Checked Lean proofs

- [Unified lower bounds and exact witnesses for all counts, including zero](GlobalBridgeAllCounts.lean)
- [Global lower bounds and preservation of internal bridges](GlobalBridgeMinimum.lean)
- [Exact-count extremal realizations for all positive bridge counts](GlobalBridgeSharp.lean)
- [Region bounds and equality cases](BRIDGE-COUNT-LOWER-BOUNDS.md)

The theorem and the constructions use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
