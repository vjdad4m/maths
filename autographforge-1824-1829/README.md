# AutoGraphForge 1824 and 1829: two small exact counterexamples

- **1824:** The triangular prism is cubic and K₄-free, with vertex-cover number 4 and total domination number 2. The proposed bound is 10/3.
- **1829:** The four-vertex path is connected and subcubic. Its triameter is 6 and its matching number is at most 2, so the proposed upper bound is at most 3. The Lean proof uses the general fact that disjoint two-vertex edges in a matching occupy twice as many vertices as the number of edges.

[Prism and its exact values](PrismTotalCover.lean) · [Path proof](PathTriameterMatching.lean) · [Sources](sources.md)
