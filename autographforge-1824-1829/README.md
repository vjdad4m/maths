# Exact prism and path comparisons

**Catalogue correction.** These checked inequalities are standalone results, not refutations of the pinned catalogue entries previously linked here. The catalogue compares edge cover to sub-total domination and zero forcing to matching; these proofs concern different invariants.

- **Vertex cover versus total domination:** The triangular prism is cubic and K₄-free, with vertex-cover number 4 and total domination number 2. The proposed bound is 10/3.
- **Triameter versus matching:** The four-vertex path is connected and subcubic. Its triameter is 6 and its matching number is at most 2, so the proposed upper bound is at most 3. The Lean proof uses the general fact that disjoint two-vertex edges in a matching occupy twice as many vertices as the number of edges.

[Prism and its exact values](PrismTotalCover.lean) · [Path proof](PathTriameterMatching.lean) · [Sources](sources.md)

## Both slopes fail by an unbounded margin

For the cover comparison, use a cyclic chain of pairs of triangles. In each pair, keep two matching edges internal and use the third pair of ports to link consecutive pairs. On 6m vertices, the graph is connected, cubic and K₄-free. Its vertex-cover number is exactly 4m and its total domination number exactly 2m. Every triangle needs two cover vertices; omitting different port indices on the two sides gives a valid cover. One designated matched pair per cell gives total domination, and the degree-three union of neighborhoods proves the lower bound. Thus no coefficient below 2 works with a fixed additive allowance.

For the triameter comparison, paths have triameter at least twice their length, while the matching number is at most half the order. No coefficient below 4 works even with an arbitrary fixed additive allowance.

[Triangle necklace structure](TriangleNecklace.lean) · [Exact necklace invariants](TriangleNecklaceExact.lean) · [Path family slope](PathMatchingScale.lean)
