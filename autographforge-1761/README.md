# AutoGraphForge 1761: well-splitting versus independence

**Refuted.** The connected, K₄-free Paley graph on 17 vertices has independence number **3** and well-splitting number **12**. The proposed bound is only 6.

The well-splitting number is the least number of deleted vertices such that each retained component has at most half the retained vertices, rounded up. If at least six vertices were retained, a balanced component of size at least three would have at least three vertices outside it. Three vertices of the Paley graph have at most two common distinct nonneighbors, which rules this out.

The retained components would therefore all have size at most two. There are at most three of them, because taking one representative per component makes an independent set. The only remaining possibility is six vertices in three pairs. All edges across the pairs would have to occur in the complement. Lean checks that the common antipodes of any distinct pair contain at most two vertices of relative degree at least two, which excludes those three pairs. For sharpness, retaining 5, 6, 11, 12 and 16 gives groups of sizes two and three with no edges between them.

[Paley graph and local certificates](PaleySeventeen.lean) · [Three-pair obstruction](PaleyCrossObstruction.lean) · [Balanced partition exclusion](PaleyPartition.lean) · [Exact well-splitting theorem](PaleyWellSplitting.lean) · [Sources](sources.md)
