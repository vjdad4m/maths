# Sharp spanning-path threshold from a sparse complement

**Theorem.** A connected simple graph on n ≥ 9 vertices with at most 2n−6 missing edges has a Hamiltonian path. No matching-number condition is needed.

**Sharpness theorem.** For every n ≥ 4, there is a connected graph on n vertices with 2n−5 missing edges and no Hamiltonian path. Attach two leaves to the same vertex of K_(n−2). The proof checks the connectedness, exact complement edge count, and nonexistence of a spanning path in Lean.

This extends the large-order coverage of the [repository's Graffiti.pc #208 proof](../graffiti-208/Proof208.lean). It is not a claim that the density theorem is new to the literature. The order cutoff matters: K₃ joined to five independent vertices misses 10 = 2·8−6 edges and is not traceable (this particular example is not formalized here).

The proof saturates a hypothetical counterexample without making it traceable. Ore closure forces every edge of the complement to have degree sum ≥ n, and connectivity bounds the maximum complement degree Δ by n−2. If q=n−Δ, counting neighbours gives Δ(q+1)≤2m. The identity Δ(q+1)−4(n−3)=(q−3)(Δ−4) leaves just q=2 or a tight q=3 case. A three-vertex edge count excludes q=2 and the tight case gives degree ≤3 away from the maximum-degree vertex, excluding that case too.

The standalone Lean file incorporates the repo's [OreSpliceIndex189](../graffiti-189-complete-degree-four/src/OreSpliceIndex189.lean) and [OreClosure189](../graffiti-189-complete-degree-four/src/OreClosure189.lean) lemmas, ported to current list and graph APIs. Checked on Lean 4.33.1 with warnings as errors; the bound and sharpness use only propext, Classical.choice, Quot.sound.

## Prior result

The density threshold and its edge-maximal exceptions were already proved by Bo Ning and Jun Ge, *Spectral radius and Hamiltonian properties of graphs*, Linear and Multilinear Algebra 63(8) (2015), 1520–1530, [Lemma 4](https://arxiv.org/pdf/1309.0217#page=5), [DOI](https://doi.org/10.1080/03081087.2014.947984). This repository gives an independent Lean formalization of the threshold and its all-orders sharpness family; it does not yet formalize the classification of every exception.
