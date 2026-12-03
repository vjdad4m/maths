# AutoGraphForge 1802: triameter in triangle-free subcubic graphs

**Proved and sharpened.** A nontrivial connected triangle-free subcubic graph has triameter at least 3Δ−3. The exact smallest triameters at fixed maximum degree Δ=1, 2, 3 are **0, 4, 6**, respectively. The source's maximum starts at zero if there is no triple.

If a vertex has two neighbors, the vertex and those neighbors have mutual distances 1, 1 and 2: the two neighbors cannot be adjacent in a triangle-free graph. If a vertex has three neighbors, those neighbors alone form a triple with all distances exactly two. These local lower bounds apply without any maximum-degree restriction, since each selected triple is in a single component. Stars with one, two and three leaves attain the three minimum values.

[Local bound](TriangleFreeTriameter.lean) · [Exact examples](SharpTriameterStars.lean) · [Sources](sources.md)
