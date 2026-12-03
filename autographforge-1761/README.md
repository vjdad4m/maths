# AutoGraphForge 1763: well-splitting versus independence

**Refuted.** The connected, K₄-free Paley graph on 17 vertices has independence number **3** and well-splitting number **12**. The proposed bound is only 6.

The well-splitting number is the least number of deleted vertices such that each retained component has at most half the retained vertices, rounded up. If at least six vertices were retained, a balanced component of size at least three would have at least three vertices outside it. Three vertices of the Paley graph have at most two common distinct nonneighbors, which rules this out.

The retained components would therefore all have size at most two. There are at most three of them, because taking one representative per component makes an independent set. The only remaining possibility is six vertices in three pairs. All edges across the pairs would have to occur in the complement. Lean checks that the common antipodes of any distinct pair contain at most two vertices of relative degree at least two, which excludes those three pairs. For sharpness, retaining 5, 6, 11, 12 and 16 gives groups of sizes two and three with no edges between them.

[Paley graph and local certificates](PaleySeventeen.lean) · [Three-pair obstruction](PaleyCrossObstruction.lean) · [Balanced partition exclusion](PaleyPartition.lean) · [Exact well-splitting theorem](PaleyWellSplitting.lean) · [Sources](sources.md)

## Exact blow-up family

Replace each Paley vertex by m independent twins, for any m≥1, and each edge by all cross edges between its two twin sets. The resulting graph stays connected and K₄-free. Its independence number is exactly **3m**, and its well-splitting number is exactly **12m**. No fixed additive term can rescue the proposed coefficient two.

For the lower bound, project any retained set onto the base Paley graph. If at most five base vertices survive, at most 5m vertices survive. Otherwise the projected graph has a component containing at least three base vertices, since components of size at most two cannot fill six vertices without the three-pair obstruction. At most two base vertices lie outside that component, by the common-antipode bound. All twins in the large projected component are connected in the retained graph. Balancing against at most 2m vertices outside it allows at most 4m+1≤5m vertices overall.

For the upper bound, keep all twins of the base vertices 0, 1, 6, 7 and 12. They give two pairs and one singleton in the base; every resulting component has at most 2m of the 5m retained vertices. Hence deleting exactly 12m vertices suffices.

[Connectedness and clique/independence numbers](PaleyBlowup.lean) · [Retention bound](PaleyBlowupRetention.lean) · [Exact splitting and unbounded gap](PaleyBlowupSplitting.lean)
