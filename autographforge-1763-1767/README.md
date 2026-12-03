# Three total-domination bounds for claw-free trees

**Proved:** AutoGraphForge normalized rows 1763, 1766 and 1767. In every nontrivial claw-free tree, the total domination number minus one is at most each of the radius, matching number and vertex-cover number.

A tree is triangle-free, so a vertex of degree at least three would give an induced claw. Thus the maximum degree is at most two. A longest path cannot have an outside neighbor at an endpoint, and an internal vertex already has two neighbors on the path. Connectivity makes the path spanning, and acyclicity makes it the entire graph.

On a path of order n, take positions congruent to 1 or 2 modulo four, in zero-based indexing, and also position n−2 if it was not already taken. Every vertex has a selected neighbor. The resulting set has at most floor(n/2)+1 vertices. The endpoints are distance n−1 apart, so the radius is at least floor(n/2). The floor(n/2) disjoint consecutive pairs (0,1), (2,3), … form a matching, and any vertex cover meets every pair.

[Tree structure](ClawFreeTreePath.lean) · [Total domination](PathTotalDomination.lean) · [Radius bound](PathRadius.lean) · [Matching and cover](PathMatchingCover.lean) · [Sources](sources.md)
