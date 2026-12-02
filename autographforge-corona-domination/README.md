# Sixteen Lean counterexamples to AutoGraphForge pilot bounds

The clique corona consists of K_m with one private leaf attached to each clique vertex. Each private leaf needs either itself or its support in any dominating set, so γ=m; the private edges also give a perfect matching of size m.

- **m=5** refutes fourteen entries. The graph has 10 vertices, 15 edges, 10 triangles, mean degree 3, diameter at most 3, and adjacency spectral radius exactly 2+√5 (positive eigenvector and elementary maximum-row-ratio bound).
- **m=9** refutes entry 19: n=18, χ=ω=γ=9, so the proposed bound is 2³=8.
- **m=6** refutes entry 262: γ=ν=6 and there are 20 triangles, so the proposed lower bound on ν is min(7,10)=7.

Numbers below are **zero-based** indices in the [pinned pilot JSON](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/conjecturing_survivors.json), not ranked-audit positions. No claim is made about novelty beyond checking those exact entries.

- 9: `gamma(x) <= maximum(diameter(x), alpha(x) - 1)`
- 12: `gamma(x) <= ceil(order(x)/avg_degree(x))`
- 14: `gamma(x) <= maximum(floor(spectral_radius(x)), order(x)/triangles(x))`
- 15: `gamma(x) <= min_degree(x)/triangles(x) + spectral_radius(x)`
- 18: `gamma(x) <= maximum(omega(x) - 1, size(x)/triangles(x))`
- 19: `gamma(x) <= (order(x)/chi(x))^sqrt(omega(x))`
- 24: `gamma(x) <= ceil((order(x) - 1)/avg_degree(x))`
- 25: `gamma(x) <= ceil(order(x)/ceil(avg_degree(x)))`
- 27: `gamma(x) <= maximum(max_degree(x) - 1, order(x)/triangles(x))`
- 29: `gamma(x) <= alpha(x)/triangles(x) + spectral_radius(x) - 1`
- 86: `spectral_radius(x) <= order(x)^2/(gamma(x)*max_degree(x))`
- 162: `spectral_radius(x) >= minimum(gamma(x), triangles(x))`
- 191: `spectral_radius(x) >= minimum(gamma(x), 1/4*omega(x)^2)`
- 199: `spectral_radius(x) >= minimum(gamma(x), alg_conn(x) + triangles(x))`
- 206: `spectral_radius(x) >= -min_degree(x)/triangles(x) + gamma(x)`
- 262: `nu(x) >= minimum(gamma(x) + 1, 1/2*triangles(x))`

Checked with Lean 4.33.1 and warnings as errors. All exported disproofs use only `propext`, `Classical.choice`, and `Quot.sound`.
