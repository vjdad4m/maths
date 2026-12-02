# Ten AutoGraphForge pilot survivor counterexamples

A 5-clique with one private pendant leaf on each clique vertex (the corona K₅ ⊙ K₁) is connected and has ten vertices, fifteen edges, ten triangles, and mean degree 3. Every dominating set must meet all five disjoint core–pendant pairs; the five core vertices do dominate. Therefore its domination number is exactly 5.

| AutoGraphForge upper bound for domination number | Right-hand side on K₅ ⊙ K₁ |
| --- | ---: |
| `maximum(diameter(x), alpha(x) - 1)` | at most 4 |
| `ceil(order(x)/avg_degree(x))` | 4 |
| `maximum(omega(x) - 1, size(x)/triangles(x))` | at most 4 |
| `ceil((order(x) - 1)/avg_degree(x))` | 3 |
| `ceil(order(x)/ceil(avg_degree(x)))` | 4 |
| `maximum(max_degree(x) - 1, order(x)/triangles(x))` | at most 4 |

The exact statements are in [the pinned pilot JSON](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/conjecturing_survivors.json), zero-based entries 9, 12, 18, 24, 25, and 27. The [pipeline](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/pipeline/conjecturing/run_conjecturing.sage) defines the invariants. These are pilot JSON entries, not line numbers of the separately pinned normalized survivor list. This refutes the inequalities interpreted universally on connected simple graphs; it does not contradict the fact that they passed the original finite test corpus.

`CoronaSurvivors.lean` checks connectedness, degree arithmetic, the exact domination number, diameter, clique and independence bounds, edge and triangle counts, and all six strict counterexample inequalities. Lean 4.33.1 replay with warnings as errors exited successfully. The exported counterexample theorems use only propext, Classical.choice, and Quot.sound.

## Four additional spectral counterexamples

The largest real adjacency eigenvalue is exactly `2 + sqrt(5)`. The positive vector with that value on each clique vertex and value 1 on each leaf is an eigenvector. A weighted maximum-coordinate estimate shows that no real eigenvalue has larger absolute value. This matches the pipeline's largest-eigenvalue definition of spectral radius.

| JSON entry | Exact bound | Comparison on the same graph |
| ---: | --- | --- |
| 14 | `gamma(x) <= maximum(floor(spectral_radius(x)), order(x)/triangles(x))` | `5 > 4` |
| 15 | `gamma(x) <= min_degree(x)/triangles(x) + spectral_radius(x)` | `5 > 1/10 + 2 + sqrt(5)` |
| 86 | `spectral_radius(x) <= order(x)^2/(gamma(x)*max_degree(x))` | `2 + sqrt(5) > 4` |
| 162 | `spectral_radius(x) >= minimum(gamma(x), triangles(x))` | `2 + sqrt(5) < 5` |

Both new counterexample theorems passed the same strict Lean replay and use only standard axioms.
