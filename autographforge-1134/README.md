# Exact triameter and burning in diameter two

For a connected simple graph on at least three vertices, with all distances at most two, the triameter is 3 plus the maximum number of missing edges on a triple. It is therefore 6 precisely when there is an independent triple; otherwise it is 5 if a vertex misses two distinct others, 4 if there is any nonedge, and 3 if the graph is complete. These are exact alternatives.

In the same diameter range, a connected nontrivial graph burns in two legal rounds exactly when some vertex has degree at least the order minus two. Otherwise its burning number is three.

For regular graphs the main consequences are:

| Normalized candidate | Lean check |
| --- | --- |
| [1128](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1128) | triameter ≤ 3 × Slater number |
| [1129](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1129) | 2 × triameter ≤ 3 × Roman domination number |
| [1134](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1134) | triameter ≤ 2 × legal burning number |

The upper bounds are not restricted to cographs. Connected cographs have diameter at most two, giving the named corollaries. For 1129/1134 the graph distance and burning conventions are applied on the connected domain. In each bound any possible strict violation forces a small parameter value; regularity then makes the graph complete or its complement a matching, with triameter at most four. The proof of the Roman comparison separately rules out weight three on a regular graph unless it is this dense.

All three constants are attained simultaneously on the balanced complete bipartite graph K₃,₃: triameter 6, Slater 2, Roman domination 4, legal burning 3. The three-leaf star shows all three bounds fail if regularity is simply dropped.

Lean 4.33.1: check `TriameterTwo`, `ShortDomination`, `ShortBurning`, and `SharpTriameter` in dependency order. Existing modules `CographDistances` (autographforge-521), `SlaterResidue` (autographforge-95), `BurningLegalization` (autographforge-1164), and `CompleteBipartiteZ` (autographforge-1122) supply the common definitions. The audited theorems use only standard Lean axioms.
