# Claw-free subcubic edge cover versus sub-total domination

[Physical line 1826 in AutoGraphForge's pinned catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1826) proposes that the edge-cover number is at most five thirds of the sub-total domination number. The sub-total domination number is the smallest number of vertices whose degrees sum to at least the graph's order.

**With connectedness the bound is true and sharp.** In any connected claw-free graph of order at least two, the edge-cover number is exactly the ceiling of half the order. In a longest path, the edge at one end can be removed while leaving the rest connected: otherwise the second vertex has a neighbor in another component, and either there is a claw or swapping the last two vertices extends the path. Induction gives the edge cover. In a subcubic graph the degree sum then gives the proposed bound. A connected ring of three triangles has edge cover 5 and sub-total domination 3, attaining equality.

**Without connectedness the written bound is false, even with no isolated vertices.** Take three disjoint copies of K₄ with one edge subdivided. Each five-vertex component requires at least three cover edges and admits a cover of that size. There are twelve degree-three vertices in total, so five suffice to supply degree sum 15 and four do not. The exact values are 9 and 5, so the proposed upper bound is only 25/3.

[Removable edge lemma](ClawFreeRemovableEdge.lean) · [Edge-cover construction](ClawFreeEdgeCover.lean) · [Connected degree bound](ClawFreeDegreeCoverBound.lean) · [Disconnected lower bound](BlockCoverLower.lean) · [Both examples](ClawFreeDegreeCoverExamples.lean)

## Best constants and exact connected frontier

For any isolate-free claw-free subcubic graph, including disconnected graphs, the best universal ratio is **23/12**. In each connected component of order n, let x denote the number of degree-three vertices. A cover of size ceiling(n/2) satisfies 12e+x≤8n. For odd n at least five, the handshaking lemma gives x≤n−1; on three vertices x=0. Summing over components and using n≤3t and n≤2t+x for sub-total domination t gives 12e≤23t. The disjoint union of three five-vertex subdivided-edge K₄ caps and seven triangles attains equality, with exact edge cover 23 and exact sub-total domination 12.

For connected graphs and each possible sub-total value t≥2, the exact maximum edge-cover number is floor((3t+1)/2). Put t triangles on a ring and connect adjacent triangles through distinct ports. There are t degree-three ports available for a full degree-sum witness, and the order is 3t. The case t=5 also refutes [physical line 1801](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1801), even under connectedness: the actual edge-cover number is 8, exceeding the proposed 135/17.

[Sharp disconnected bound](ClawFreeCoverSharpBound.lean) · [Sharp witness](ClawFreeCoverSharpWitness.lean) · [Connected frontier and line 1801](ClawFreeRingFamily.lean)
