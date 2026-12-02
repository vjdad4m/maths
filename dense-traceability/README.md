# Spanning paths from a sparse complement

**Theorem.** A connected simple graph on n ≥ 9 vertices with at most 2n−6 missing edges has a Hamiltonian path. No matching-number condition is needed.

This extends the large-order coverage of the [repository's Graffiti.pc #208 proof](../graffiti-208/Proof208.lean). It is not a claim that the density theorem is new to the literature. The constant is sharp: attach two leaves to the same vertex of K_(n−2). That graph misses 2n−5 edges and cannot have a spanning path. The order cutoff matters: K₃ joined to five independent vertices misses 10 = 2·8−6 edges and is not traceable. These two examples are described here combinatorially, not Lean-checked in this file.

The proof takes an edge-maximal nontraceable supergraph. Ore closure forces every edge of the complement to have degree sum ≥ n, and connectivity bounds the maximum complement degree Δ by n−2. Writing q=n−Δ, counting the Δ neighbours of a maximum-degree vertex gives Δ(q+1)≤2m. The identity Δ(q+1)−4(n−3)=(q−3)(Δ−4) leaves just q=2 or a tight q=3 case. A separate three-vertex edge count excludes q=2 and the tight case gives degree ≤3 away from the maximum-degree vertex, excluding that case too.

The standalone Lean file incorporates the repo's [OreSpliceIndex189](../graffiti-189-complete-degree-four/src/OreSpliceIndex189.lean) and [OreClosure189](../graffiti-189-complete-degree-four/src/OreClosure189.lean) lemmas, ported to current list and graph APIs. Checked on Lean 4.33.1 with warnings as errors; the final theorem uses only propext, Classical.choice, Quot.sound.
