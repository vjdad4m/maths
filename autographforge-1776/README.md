# AutoGraphForge 1776, 1808 and 1843: Eulerian planar well-splitting

**All three refuted.** A connected bipartite Eulerian planar graph on 52 vertices has well-splitting number at least 5. Its clique number is 2, so rows 1776 and 1808 predict upper bounds of 3 and 4, respectively. Row 1843 predicts minimum degree plus two, which is 4: every vertex has positive even degree and a corner has degree 2. Deleting the six main-diagonal grid vertices leaves two shores of 23, yielding a checked splitting interval of [5, 6].

Start with a 6×6 grid. On each side pair the four noncorner vertices consecutively. Add a parallel path of length three to each of the eight paired edges, using two new vertices per path. This fixes the odd boundary degrees, respects the bipartition, and admits a straight-line planar drawing. Lean checks the drawing using explicit integer coordinates.

After at most four deletions, the untouched rows and columns form a connected backbone. If at most three deletions were in the grid, the backbone contains at least 36−3²=27 vertices. Otherwise all four were in the grid; the backbone has at least 36−4²=20 vertices, and at least four of the added paths attach to it, contributing eight more vertices. In either case one component is larger than half the original order, so the same obstruction works whether the half-order threshold uses the original or retained order.

[First bound refuted](EulerianGridFinish.lean) · [Common counterexample](EulerianGridFour.lean) · [Third refutation and six-deletion witness](EulerianGridUpper.lean) · [Drawing certificate](EulerianGridPlanar.lean) · [Sources](sources.md)
