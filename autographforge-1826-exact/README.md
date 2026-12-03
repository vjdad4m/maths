# Claw-free subcubic edge cover versus sub-total domination

[Physical line 1826 in AutoGraphForge's pinned catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1826) proposes that the edge-cover number is at most five thirds of the sub-total domination number. The sub-total domination number is the smallest number of vertices whose degrees sum to at least the graph's order.

**With connectedness the bound is true and sharp.** In any connected claw-free graph of order at least two, the edge-cover number is exactly the ceiling of half the order. In a longest path, the edge at one end can be removed while leaving the rest connected: otherwise the second vertex has a neighbor in another component, and either there is a claw or swapping the last two vertices extends the path. Induction gives the edge cover. In a subcubic graph the degree sum then gives the proposed bound. A connected ring of three triangles has edge cover 5 and sub-total domination 3, attaining equality.

**Without connectedness the written bound is false, even with no isolated vertices.** Take three disjoint copies of K₄ with one edge subdivided. Each five-vertex component requires at least three cover edges and admits a cover of that size. There are twelve degree-three vertices in total, so five suffice to supply degree sum 15 and four do not. The exact values are 9 and 5, so the proposed upper bound is only 25/3.

[Removable edge lemma](ClawFreeRemovableEdge.lean) · [Edge-cover construction](ClawFreeEdgeCover.lean) · [Connected degree bound](ClawFreeDegreeCoverBound.lean) · [Disconnected lower bound](BlockCoverLower.lean) · [Both examples](ClawFreeDegreeCoverExamples.lean)
