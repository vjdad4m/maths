# Cograph spectral bounds and four AutoGraphForge entries

The physical rows [5012–5016 in the pinned normalized catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5012-L5016) now have four independent formal proofs in this directory (row 5015 instead has a counterexample in the neighboring Hoffman–Singleton directory).

- [5012 and 5016](SpectralElementaryRows.lean): a triangle-free graph has clique number at most two and any graph with an edge has largest Laplacian root at least two. A nonempty cubic graph has largest Laplacian root at least four.
- [5013](CographSpectralRows.lean): on connected cographs with at least two vertices, `3 meanDistance−1 ≤ λmax`. The top Laplacian root equals the order `n`. The graph is a join across its complement components, and a nontrivial cut gives at least `n−1` edges. All distances are at most two, and every edge replaces distance two by one, yielding the bound `meanDistance ≤ 2−2/n`. The scalar inequality reduces to `(n−2)(n−3) ≥ 0` for integer `n≥2`.
- [5014](CographSpectralOrder.lean): on the same connected nontrivial domain, `3 diameter/2 ≤ λmax`. The only order below three is two, where connectedness makes the diameter one.

The mean uses the sum over ordered distinct vertex pairs divided by `n(n−1)`. The cograph definition is induced-`P₄)-free. The statements use the three standard Lean axioms only.

[All Laplacian roots of a finite cograph are integral](CographSpectralIntegral.lean). The proof is by strong induction on the vertex count. An induced subgraph of a cograph is a cograph, and complementation preserves the cograph condition because the complementary four-vertex path is again a path. If the graph is disconnected, each root belongs to a smaller component. If it is connected with at least two vertices, its complement is disconnected. Every root other than 0 and the order reflects to a root of the complement, then reduces to a smaller component. This is a formal proof of the classical integrality property.

[Exact threshold at 3](LapThreeComponents.lean): all Laplacian roots are at most 3 if and only if every connected component has at most three vertices. A four-vertex path as a subgraph supplies the Rayleigh witness `(1,−2,2,−1)` with energy 34 and squared norm 10, forcing a spectral upper bound of at least `17/5`. Therefore the threshold excludes induced four-vertex paths. Each connected component is a cograph and its order is a Laplacian root unless it is a singleton. The converse follows from the general upper bound by component order.

[Eleven consequences, physical rows 5036–5046](LapThreeCatalogue.lean), check the specified combinations of chordality (no induced cycle of length at least four), cograph, planarity, claw-freeness, `K₄`-freeness, and subcubic degree. No connectedness assumption is needed on these rows.
