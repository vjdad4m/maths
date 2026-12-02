# AutoGraphForge normalized row 149: power domination versus burning on cographs

**Proved for every finite order.** As stated in [normalized survivor line 149](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L149), if a nontrivial connected graph is a cograph then `power domination + 1 ≤ burning`. The Lean predicate is the literal induced-P₄ exclusion from the [pinned source](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/lean_project/LeanProject/GraphInvariants.lean).

Lean first proves that a connected nontrivial cograph has disconnected complement. Starting from an adjacent pair, extend a largest vertex set whose induced complement is disconnected. If an outside vertex meets a complement component both with an edge and with a nonedge, cross that boundary in the complement and choose a nonneighbor in another component; these give an induced P₄ unless the vertex can be added while preserving disconnection. Picking one vertex from each of two complement components then observes the whole graph immediately, so two seeds suffice. If the burning number is two, the first fire already sees all but possibly the second ignition, and that last vertex is forced by one of its observed neighbors. On a nontrivial graph the burning number is at least two.

`CographBurning.power_add_one_le_burning` and the proof of complement disconnection were checked in Lean 4.33.1 with warnings as errors; the audited proofs use only `propext`, `Classical.choice`, and `Quot.sound`.

## Two additional normalized rows

The same connected-cograph argument proves [row 140](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L140) and [row 143](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L143): domination number, Slater number, and radius are equal. Their common value is **1 exactly when there is a universal vertex**, and **2 otherwise**. Two vertices from different complement components have open neighborhoods covering all vertices. This gives a two-vertex dominating set, is enough for the Slater degree-sum criterion, and puts the graph within distance 2 of either selected vertex. All three size-one criteria are exactly the universal-vertex condition.

The open cover also proves that the total domination number is exactly 2. These results are in `cograph_radius_domination_slater` and `cograph_total_domination_eq_two` and have the same strict Lean check.

## Disconnected cographs and total domination

For a finite cograph with no isolated vertices and c connected components, total domination is exactly **2c**. Every component has an adjacent pair whose open neighborhoods cover it, and every total dominating set meets every component in at least two vertices. Every power dominating set needs at least one seed per component, proving [normalized row 135](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L135). Every burning schedule must use at least c+1 rounds: each component needs a source other than the final one, whose radius is zero and cannot cover a two-vertex component. This proves [normalized row 137](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L137), with infinite distance between separate components in the formal burning definition.

The absence of isolated vertices is the [defined domain of GraphCalc total domination](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/domination.html), not an additional limitation on cases where the source invariant is defined. The exported theorems `cograph_total_le_twice_power` and `cograph_total_le_twice_burning_minus_two` pass the same strict Lean check.

## Exact burning number without isolated vertices

For a nonempty cograph with no isolated vertices and **c** components, burning is **c+1** if some component admits a radius-one ball leaving at most one vertex of that component uncovered, and **c+2** otherwise. Every component has a radius-two center, giving the c+2 schedule. To use c+1 rounds the first c ignitions must be in distinct components. The last of those components receives a radius-one ball, and the final ignition only has radius zero. This is possible exactly when that component has the stated near-center property. Both directions are checked by `cograph_exact_burning_without_isolates`.

## Claw-free cographs

[Normalized row 280](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L280) also holds at every finite order: **burning ≤ power domination + 1**. The proof allows disconnected graphs and isolated vertices. In a connected claw-free cograph, every lone power-domination seed misses at most one vertex in its closed neighborhood. To show this, restrict to its component of the complement. That induced graph in the original graph is disconnected; each of its connected components is a clique, or a vertex outside it would see three independent neighbors. Any two initially unseen vertices then stop all subsequent forces. Applying this componentwise, if power domination uses exactly one seed per component, the graph can burn in at most c+1 rounds; otherwise the universal c+2 bound suffices.

Combining rows 149 and 280 gives **burning = power domination + 1** on every nontrivial connected claw-free cograph. The Lean file checks the equivalence between the ordinary and extended distance definitions on connected graphs; all results use only the standard axioms.

## Triangle-free and bipartite cographs

[Normalized row 351](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L351) asks for **burning ≤ power domination + 1** on bipartite cographs. The Lean proof actually uses only triangle-freeness and allows disconnected graphs and isolated vertices. In a connected nontrivial triangle-free cograph, vertices of a component of the complement form an independent set in the original graph; any edge within it would form a triangle with an outside vertex. Hence two unseen vertices block all forces from a lone seed. If power domination needs only one seed per component, each component admits a near-center; otherwise the component-count plus two upper bound suffices.

The exact checker exports `trianglefree_cograph_burning_le_power_add_one` and `bipartite_cograph_burning_le_power_add_one` with standard axioms only.
