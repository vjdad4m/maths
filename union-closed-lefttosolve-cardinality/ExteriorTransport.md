# Weighted witnesses by transporting exterior fibers

Fix a cut \(T\), and let \(H_R\) consist of the traces \(A\cap T\)
for the members with exterior \(R=A\setminus T\). The cut itself
does not have to be a member of the family.

**Exterior promotion.** For a point \(y\) outside the cut, assign
each occupied exterior \(R\) missing \(y\) a distinct larger
exterior \(S\) containing \(y\). If \(H_R\subseteq H_S\), every
source member can keep its trace when it moves. This injects
missing members into larger present members, proving the weighted
inequality at \(y\). When \(S=R\cup B\) for a pure exterior
member \(B\), union closure gives the trace inclusion automatically.
Two consequences are checked in `CardinalityExteriorPromotion.lean`:

- If occupied exteriors are empty, full, or one-point deletions of
  the full exterior, every point in a pure one-point deletion is
  a witness. This explains an exterior witness in the three-gate
  counterexample without needing a score calculation.
- A distinct pure target for the empty exterior can be combined
  with ordinary insertion into all other missing exteriors, using
  a size bound to avoid collisions.

**Matching criterion.** Use a bipartite graph whose edges are the
allowed promotions above. Hall's condition on that graph guarantees
a weighted witness. Different exteriors can take different routes.
See `CardinalityExteriorHall.lean`.

**Rank transport.** Neither support inclusion nor identical traces
are essential. Relabel the traces injectively within each distinct
destination exterior, and require only that every member's total
size increases by at least one. See
`CardinalityTwoLevelTransport.lean`.

**Pure lattice projection.** If every projected exterior is itself
a member of the original family, and the exterior projection is
closed under intersections, then a nonempty exterior has a
weighted witness, regardless of the shape of the traces on the
cut. The most frequent exterior point has a minimal completion
block that can be added injectively to every missing exterior.
This gives a directly structural arbitrarily sized class with no
bound on the overlap. See `CardinalityExteriorLatticeProjection.lean`.
