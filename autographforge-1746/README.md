# AutoGraphForge 1746: diameter of claw-free regular graphs

**Refuted.** A connected claw-free cubic graph on 22 vertices has diameter exactly 13 and independence number exactly 8. The proposed right-hand side is 11.5.

Connect two diamonds in a chain between identical seven-vertex caps. Each cap is obtained by subdividing an edge of K₄ and replacing its new degree-two vertex by a triangle, using its spare triangle vertex as the port. Each vertex of the completed cubic graph has two adjacent neighbors, so none is the center of an induced claw.

A cap, the middle pair of diamonds and the other cap each have independence number at most three. The only independent triple inside either cap contains its port. If both ports are selected, they exclude the outermost two middle vertices. The remaining middle vertices partition into two triangles, so any independent set has at most eight vertices. A checked eight-element set attains the bound.

An edge-Lipschitz height function gives distance at least 13 between the two extremes. Each half of the graph is within six of its endpoint of the middle bridge, so all distances are at most 13.

[Graph and claw-freeness](ClawFreeDiamondWitness.lean) · [Exact independence](ClawFreeDiamondIndep.lean) · [Exact diameter](ClawFreeDiamondDiameter.lean) · [Source](sources.md)
