# AutoGraphForge 1792: a planar graph with splitting 8 and radius 4

**Refuted.** Take three concentric 12-cycles with matching edges between consecutive cycles. Join one apex to each boundary cycle. The resulting planar connected graph has 38 vertices, radius 4 and exact well-splitting number 8. The conjectured upper bound is exactly 7.

If both apices are removed along with at most five grid vertices, at least seven columns remain intact. Two intact columns have two arcs between them. Blocking both arcs in every one of the three rows takes at least six grid deletions, since the arcs only share the intact endpoints. The intact columns therefore form one connected core on at least 21 vertices. If an apex survives, it connects all intact columns; counting the remaining apices and grid deletions shows their component is still too large to well-split after at most seven deletions.

Deleting both apices and two opposite columns leaves two 15-vertex components, so eight deletions suffice. Lean checks the splitting argument, exact radius, and integer straight-line drawing.

[Exact splitting](SmallCappedExact.lean) · [Exact radius](SmallCappedRadius.lean) · [Planar drawing](SmallCappedPlanar.lean) · [Counterexample](SmallCappedCounterexample.lean) · [Sources](sources.md)
