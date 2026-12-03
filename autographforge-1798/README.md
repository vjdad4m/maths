# AutoGraphForge 1800: power domination versus triameter

**Refuted even for subcubic trees.** A 63-vertex binary tree has power domination number 16 and triameter at most 28. The conjecture would require its triameter to be at least 30.

More generally, put a vertex at every integer label 1 through 4m−1, with parent floor(label/2) for each nonroot vertex. Lean checks that this is a tree of maximum degree at most three and that its power domination number is exactly m. Each of the m sibling leaf-pairs must have a seed in its two leaves or their parent: without one, the parent can never force the first of the two unobserved leaves. These triples are disjoint. Conversely, selecting all m parents observes the bottom two layers immediately, then the forcing process travels upward.

When m=2^h, every vertex is at distance at most h+1 from the root. Among three nonroot vertices, at least two can reach the root through the same first child, saving two in the perimeter bound. Thus the triameter is at most 6h+4. Lean also proves that no fixed affine function of triameter can bound the power domination number from above, even on these subcubic trees.

[Heap graph and distance bounds](HeapTree.lean) · [Exact power domination](HeapPowerNumber.lean) · [Tree certificate and affine separation](HeapPowerSeparation.lean) · [Smaller 63-vertex counterexample](HeapTriameterSharper.lean) · [Sources](sources.md)
