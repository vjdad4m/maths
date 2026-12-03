# Two exact matching bounds for three terminal arms

These lemmas address two configurations relevant to
[normalized rows 5103 and 5104](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5103-L5104).
They do not yet establish that every terminal triple in a graph
containing a four-clique admits one of the certified configurations.

* **An external edge.** Suppose three paths run from a common root to
  the terminals, sharing no vertex except the root. If there is an edge
  with both ends outside these paths, the sum of the three terminal
  distances is at most `4m − 2` in integer arithmetic. Pair consecutive
  vertices on each arm and use the root on an odd arm when needed.
  The external edge extends that matching by one.
* **Three distinct clique ports.** Suppose the three terminal paths
  start at distinct vertices of a four-clique, have otherwise disjoint
  vertices, and do not return to the clique. Pair vertices on the
  tails, use the port for each odd tail, and match the remaining
  clique vertices. The sum of the three terminal distances is at
  most `4m − 3`.

Here `m` is the maximum matching size. Both inequalities use shortest
distances in the full ambient graph, so extra edges are allowed.
[TriameterExternalMatching.lean](TriameterExternalMatching.lean) and
[TriameterCliqueArms.lean](TriameterCliqueArms.lean) verify the two
statements using only the standard kernel axioms.

[MinimalSteinerArms.lean](MinimalSteinerArms.lean) proves that a
shortest total-length system of three such connecting paths exists for
any triple in a connected graph. [SteinerArmShortcut.lean](SteinerArmShortcut.lean)
proves that an edge cannot skip vertices along an arm in a minimum
system: replacing the skipped interval preserves the path endpoints
and arm disjointness. Restricting edges between different arms is a
separate step.
