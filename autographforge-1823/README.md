# AutoGraphForge 1823: cover versus matching on claw-free cubic graphs

**Refuted.** The complete graph K₄ is connected, cubic, and claw-free. It has vertex-cover number 3 and matching number 2; the proposed upper bound is therefore 8/3, below 3.

A cover can omit at most one vertex, because any two omitted vertices are adjacent. The matching has two edges: any two disjoint edges cover all four vertices, and no third disjoint edge is possible. Lean checks the exact values and graph hypotheses.

[Lean](CompleteFourCover.lean) · [Source](sources.md)
