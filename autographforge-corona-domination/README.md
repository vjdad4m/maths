# Three AutoGraphForge pilot survivor counterexamples

The graph is a 5-clique with one private pendant leaf on each clique vertex (the corona K₅ ⊙ K₁). Its ten vertices have mean degree 3. Every dominating set must meet all five disjoint core–pendant pairs; the five core vertices do dominate. Therefore its domination number is exactly 5.

| AutoGraphForge bound | Right-hand side |
| --- | ---: |
| `gamma(x) <= ceil(order(x)/avg_degree(x))` | 4 |
| `gamma(x) <= ceil((order(x) - 1)/avg_degree(x))` | 3 |
| `gamma(x) <= ceil(order(x)/ceil(avg_degree(x)))` | 4 |

The exact statements are in [the pinned pilot JSON](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/conjecturing_survivors.json), zero-based entries 12, 24, and 25. The [pipeline](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/pipeline/conjecturing/run_conjecturing.sage) defines the invariants. These are pilot JSON entries, not line numbers of the separately pinned normalized survivor list. This refutes the inequalities interpreted universally on connected simple graphs; it does not contradict the fact that they passed the original finite test corpus.

`CoronaSurvivors.lean` checks connectedness, degree arithmetic, the exact domination number, and all three strict counterexample inequalities. Lean 4.33.1 replay with warnings as errors exited successfully. `CoronaSurvivors.three_false_bounds` uses only propext, Classical.choice, and Quot.sound.
