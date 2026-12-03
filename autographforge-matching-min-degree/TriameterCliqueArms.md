# Two exact matching bounds for three terminal arms

These lemmas address two configurations relevant to
[normalized rows 5103 and 5104](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5103-L5104).
The two configurations below are the local bounds used in the full
connected-graph proof later on this page.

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

## The full connected-graph bound

[TriameterCliqueBound.lean](TriameterCliqueBound.lean) completes the
argument: **if a finite connected graph contains a four-clique, its
triameter plus 2 is at most four times its matching number.** It
proves the numerical implication in rows 5103 and 5104 wherever the
catalogue's finite triameter is defined. The proof does not treat an
undefined or infinite distance on disconnected inputs as a finite
triameter.

Fix any three terminals and minimize the total length of a joining
system of three disjoint arms. If no more than two vertices of a
four-clique belong to that system, the other two give an external edge.
Otherwise no clique vertex can lie beyond depth one on any arm.
An edge joining different arms farther from the root would shorten
the system: retain the suffix of the farther arm, the other two
arms, and the crossing edge. Within one arm, any such edge is a
shortcut. A depth-two or deeper clique vertex would consequently
confine the intersecting clique vertices to two adjacent positions
on just one arm.

With at least three intersecting clique vertices the root must be
in the clique, since otherwise the three first vertices allow
replacing their three root edges by two clique edges. Trimming
each arm to its last clique vertex then leaves three distinct
ports. The two already-verified arm bounds therefore cover every
terminal triple.

The constant 2 is sharp. [TriameterCliqueSharp.lean](TriameterCliqueSharp.lean)
checks a four-clique with two leaves attached to one clique vertex.
Its matching number is 2. A non-hub clique vertex and the two leaves
have all three distances equal to 2, so the triameter is 6.
