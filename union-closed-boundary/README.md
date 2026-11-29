# The four highest degrees of Phan’s weighted union-closed conjecture

[Veronica Phan’s question](https://mathoverflow.net/questions/514705/further-algebraic-strengthening-of-frankls-union-closed-sets-conjecture) asks for a coordinate whose weighted comparison of set counts is nonnegative at a specified degree m. This package proves all four top degrees, m = n−4, n−3, n−2, and n−1, in the usual convention that the ground set is the union of the family, with a nonempty ground set. The theorem `phan_fourth` gives the original nested-sum inequality. It does not settle the full conjecture.

For a monomial supported on B, the coefficient on the presence side counts family members containing B and k, provided k is not in B; the coefficient on the omission side counts family members containing B but not k. Grouping the sums by B gives exactly the original inequality. In complements, B becomes the window T, and k belongs to a complement precisely when it is omitted by the original set.

The proof adapts the pairing method used in the repository’s graph-counting arguments. If every singleton is in the complement family, match every complement containing k to the result of deleting k. In a window of size at most two, the image is always a singleton or the empty set. If some singleton {k} is missing, then in any such window there is at most one complement containing k, so match it to the empty complement. These injections work for the same coordinate in every window. In particular the result allows arbitrary nonnegative monomial weights and needs only that the original family contains the full ground set, not that it is union-closed.

The three-element case uses two arguments:

* If a singleton is missing, intersecting members shows that a two-element complement containing that coordinate forces a companion in every complement containing it. A missing singleton with no pair is already good. A forced companion with a singleton in the family supplies an extra target for the matching. In the remaining case the two members of each such pair are forced together; any third vertex appearing in a window alongside them must have its singleton in the family. Thus a single coordinate works in every window in this case.
* If all singletons are present, sum over the coordinates of each window. The full powerset has balance zero by pairing subsets across each coordinate. Deleting a pattern of size at least two does not decrease the total balance in a window of size at most three. Summing with the given nonnegative weights gives at least one good coordinate. This proves the inequality even for arbitrary nonnegative weights indexed by monomial supports.

A separate theorem checks that no coefficientwise result with a universal coordinate is possible for windows of size three. Take the complement family consisting of the empty set, six singleton vertices, six edges and six consecutive three-vertex arcs of a six-cycle. The family is intersection-closed. At each vertex k, the window formed by k and its two neighbors has counts 3 on the presence side and 4 on the omission side. This refutes the stronger requirement of a single coordinate that works for every coefficient. **It is not a counterexample to Phan’s conjecture**, which may choose a coordinate after the weights are fixed.

## Four-element windows

In the intersection-closed complement family, the *core* of a coordinate is the least member containing it, obtained by intersection. A coordinate that never occurs in a complement is already good. Otherwise, a coordinate of maximum core size works pointwise when its core has size at least three: a pattern containing it is its core alone or its core plus one extra element. Match the former to the empty pattern and the latter to the extra element’s core. That extra core cannot contain the chosen coordinate, since then it would contain the maximal core as well as the extra element.

If all cores have size at most two and an element has a different singleton-core companion, use the same injection and map the unique possible pattern with two extra elements to the companion singleton. If there is no such asymmetric pair, all coordinates fall into disjoint blocks with identical cores. Project each pattern onto one representative per block and apply the averaging argument to the complete blocks in each window. Singleton representatives are present in the projected family. In windows of size four, deleting any missing non-singleton pattern changes the aggregate by a nonnegative amount. Incomplete blocks cannot occur in any pattern in the window and contribute only nonnegative balance.

`weighted_fourth` works with arbitrary nonnegative weights on windows of size at most four. `phan_fourth` transports this result back to the exact nested sums. Neither theorem claims the fifth degree or the full general conjecture.

## Fifth degree: symmetric cores

For a five-element window containing all its singleton patterns, every missing pair forces at least two missing triples containing it. Otherwise two available triples would intersect in the missing pair. Each missing triple contains at most three missing pairs, so double-counting incidences gives (2p ≤ 3t), where (p,t) count missing pairs and triples. Since (p ≤ 10), (p-t ≤ 3). If (p>0), at least one four-element pattern is missing: otherwise every pair is the intersection of three available four-element patterns. The corresponding contribution of (+3) pays for the remaining deficit in the balance.

This proves the fifth degree when all least cores are symmetric: for any (j) in the core of (k), their cores coincide. Projecting onto one representative per block preserves intersection closure, so the same five-element counting argument applies after projection. See `phan_fifth_of_symmetric_complements` for the exact weighted inequality under this condition. Two further lemmas handle any maximum core of size at least four, and any maximum core of size three that contains a proper nonempty subcore. Both give one coordinate that works in every window. The remaining asymmetric cores of size two are not covered in general.

## Fifth degree: equal weights on at least 17 elements

`phan_fifth_uniform` proves the original comparison at degree m = n−5 for any common nonnegative element weight and n ≥ 17. For the remaining asymmetric two-element core {k,l}, patterns containing k must contain its prerequisite l. In a five-element window containing both, the patterns containing k are determined by a subset of at most three distinct outside cores. If there are r such cores, the comparison at k is at least 2 + r − 2^r ≥ −3: the empty pattern, {l}, and the r outside cores all avoid k. A window containing k but not l contributes at least +1. For equal weights, the two classes have sizes choose(n−2, 3) and choose(n−2, 4), respectively. The latter is at least three times the former when n ≥ 17. The formal lemma `asymmetric_five_weighted` also covers unequal window weights if the total weight of the second class is at least three times that of the first.

### Nonuniform weights

`FifthSwap.lean` uses the product structure directly, without taking reciprocals. If asymmetric pairs exist, it suffices that one prerequisite l has at least fifteen coordinates distinct from both k and l with original weight at most the weight of l. In a window containing both k and l, at least twelve of those choices lie outside the window. Swap any such coordinate into the window and l into the original monomial; the monomial weight does not decrease. Each window containing k but not l is obtained at most four times, giving the needed factor of three. The exact nested-sum theorem is `phan_fifth_weight_swap`, including when some weights vanish.

`phan_fifth_many_roots` consequently proves the fifth degree for every nonnegative weight vector if there are at least sixteen distinct singleton prerequisites of asymmetric pairs: choose the largest-weight prerequisite. The unrestricted fifth degree remains open.

### Aggregate swap credit

`FifthAggregate.lean` sums the replacement budget against the actual monomial weights, rather than requiring every triple to leave twelve credits. At positive weights, taking replacement credit equal to the prerequisite weight divided by the replacement weight gives exactly the three-to-one mass comparison (`aggregate_ratio_iff`). For example, a unit-weight prerequisite works with thirteen unit-weight replacements and one of weight 1/4: the comparison is 3 × (598/4) ≤ 1859/4. A triple using the light replacement and two unit replacements leaves only eleven unit credits, so the previous pointwise test fails. The unrestricted fifth degree remains open.

### Zero weights

`FifthZeros.lean` handles vanishing weights by counting only windows that can contribute. If p chosen replacement coordinates have weight zero, a contributing window contains all p. A contributing four-subset has at most 4−p preimages from three-subsets, not four. For an eligible asymmetric pair, the previous requirement of fifteen coordinates at most as heavy as its prerequisite becomes eleven other such coordinates with one chosen zero, seven with two, and three with three. The exact nested-sum statement is `phan_fifth_zero_domination`.

### Positive weight envelopes

`SymmetricWeights.lean` proves in Lean that the elementary symmetric ratio e₄/e₃ is coordinatewise nondecreasing in nonnegative inputs when the denominator is positive. The proof is division-free until transport to the original complement monomials. Consequently the three-to-one swap test gets no harder when any positive replacement weight decreases, at fixed prerequisite weight. It suffices to check a simple coordinatewise upper envelope rather than the exact replacement weights.

`FifthEnvelopes.lean` transports this to Phan’s exact nested sums. For example, the earlier thirteen-unit/one-quarter profile now certifies all positive profiles with thirteen replacement weights at most the prerequisite weight and one at most a quarter of it (in the unit-prerequisite normalization checked by `one_quarter_envelope`). This does not settle the unrestricted fifth degree.

### Subprofiles and sharper thresholds

`FifthSubprofile.lean` shows that a successful positive weight envelope on a subset of replacements certifies the full swap test. In reciprocal coordinates, extend the subset by zeros; the elementary symmetric sums are unchanged. Raising those zero reciprocals to the true positive reciprocals can only improve the ratio. Thus there is no bound at all on the additional positive replacement weights.

For a unit-weight prerequisite this gives two concrete certificates: thirteen replacements bounded by one and a distinct replacement bounded by 4/11; or twelve bounded by one and a distinct replacement bounded by 2/15. The thresholds come from the exact two binomial terms for a single exceptional weight. The nested-sum connector is `phan_fifth_positive_subprofile`.

### Where the maximal deficit can occur

`FifthDeficit.lean` isolates the three-unit loss in the asymmetric-pair branch. If a window reaches that loss, it has exactly five elements, all eight possible patterns containing the pair occur, and the only five patterns avoiding the dependent coordinate are the empty set, the prerequisite singleton, and the three outside least cores. Each outside core is contained in the pair consisting of its own coordinate and the prerequisite.

The exact nested-sum theorem `phan_fifth_refined_deficit` therefore charges two units only to pair-containing windows with at least six omissions, and the third unit only to saturated windows with exactly five avoiding patterns. This replaces the earlier blanket charge of three for every pair-containing window. Bounding the mass of the bad windows for an arbitrary family is still open.

### Counting the worst triples

`FifthEligible.lean` shows that deleting the dependent coordinate and its prerequisite injects the windows with the maximal three-unit deficit into triples of eligible outsiders. An outsider is eligible if its least core is contained in its own coordinate together with the prerequisite. If the family has `n` coordinates and the selected pair has `e` eligible outsiders, the equal-weight test is therefore `2 * choose(n-2, 3) + choose(e, 3) <= choose(n-2, 4)`. It suffices to find one qualifying asymmetric pair when such pairs exist; the other structural cases were already covered.

In particular, the new bound applies at `n = 13` with at most two eligible outsiders, at `n = 14` with at most seven, at `n = 15` with at most ten, and at `n = 16` with at most twelve. The exact nested-sum theorems are `phan_fifth_uniform_eligible` and its order-13 corollary `phan_fifth_uniform_eligible_small`. The older order-17 theorem remains unconditional for equal weights.

### Compatibility graph and weighted triangles

`FifthCompatible.lean` refines the outsider count using a graph. Its vertices are the eligible outsiders for the dependent/prerequisite pair `k,l`. A pair of outsiders `i,j` is adjacent when neither `{i,j}` nor `{i,j,l}` occurs in the complement family. In a maximally deficient window, every pattern avoiding `k` contains at most one outsider, so the three remaining coordinates must form a triangle.

For arbitrary nonnegative weights, `phan_fifth_compatible_budget` proves the exact nested-sum inequality if the mass of the windows containing `k` but not `l` pays for twice the mass of windows containing both, plus the mass of the five-windows obtained by appending `k,l` to compatible triangles. At equal weights the criterion is `2 * choose(n-2, 3) + triangle_count <= choose(n-2, 4)`. Thus a triangle-free compatibility graph at a suitable pair suffices for `n >= 13`, regardless of how many eligible outsiders there are. This is a sufficient test, not a proof of the unrestricted fifth degree.

### Averaging dependents with a shared prerequisite

`FifthGroup.lean` changes the averaging unit from one dependent to a nonempty group `P` whose members all have the same prerequisite `l`. No other least core may contain a member of the group. In a five-window containing `l` and at least two members of `P`, the total balance of those members is nonnegative. The proof groups the trace by how many dependents are present: a pattern with `j` out of `q` dependents contributes `q - 2*j`. For each positive layer, the chosen dependents and the present outside cores determine the pattern. The outside cores also supply distinct patterns in the zero layer.

Thus the only windows charged a loss are those with the root and exactly one dependent; windows without the root contribute at least the number of dependents present. `phan_fifth_group_budget` transports this weighted sufficient condition to the original fifth-degree sums. It complements the compatibility-triangle test, which selects a single dependent. Neither criterion settles the unrestricted fifth degree.

`FifthGroupUniform.lean` discharges that group budget at equal nonnegative weights for any order if the group has at least three dependents. For each dependent, erase it and the shared root from a window with exactly one group member. This injects the remaining triple into the coordinates outside the group and the root, so there are at most `(n - 4).choose 3` such windows per dependent. There are exactly `(n - 2).choose 4` root-free windows per dependent. The latter is at least three times the former at every order. The same outside-core hypothesis as in `FifthGroup.lean` applies; this is not the unrestricted equal-weight result.


`FifthSmallGroup.lean` checks an abstract outsider-triple budget for orders 8 through 16. A triple is either wholly in the ordinary outsider pool or contains a foreign dependent and its designated prerequisite; each such pair is in at most `n - 4` triples. The ordinary pool may have up to `min(s+1,n-2)` elements and the foreign pool up to `min(2s,n-2-s)`, where `s` is the singleton outsider count. The checked arithmetic bounds twice the number of dense triples plus the number of extra-charge triples by `choose(n-2,4) + s * choose(n-3,3)`. The same file proves that six dependent-containing patterns force an available triple with distinct cores. It also proves that each visible singleton core contributes one extra unit when the prerequisite is absent. `FifthSmallWindow.lean` sums these singleton gains by counting windows with two prescribed coordinates, then transfers the outsider-triple budget to the actual dense and maximal-deficit windows.

`FifthUniformEight.lean` proves the original equal-weight fifth-degree inequality for **every union-closed family containing the full ground set of size at least 8**. For orders 8 through 16, the pointwise large-core and asymmetric triple cases and the symmetric-core case reduce the remaining proof to asymmetric pairs. If any singleton prerequisite has at least three dependents, use the shared-root group argument. Otherwise, each root has at most two dependents. The remaining asymmetric pair is controlled by the small-window budget: dense triples cannot contain a symmetric block and must bring the root of any foreign dependent. The worst triples contain only singletons and siblings. This combines with the earlier large-order theorem for orders 17 and up. Unequal weights and orders below 8 are not covered by this theorem.

## Every degree for families closed under both operations

`phan_lattice` proves the exact inequality at every degree when the family is also closed under intersections. In the complement family choose a coordinate k of maximum core size. Every coordinate whose core contains k has the same core as k, so these coordinates form a block that is present in every pattern containing k. Delete precisely this block. The remaining pattern is the union of the cores of its remaining elements, none of which contains k. That union stays in the complement family and reconstructing the input just requires adding back the fixed block. The same injection works in every window, with no size or weight restriction.

The underlying lemma `lattice_core_injection` needs union closure only among complement patterns avoiding the chosen k, not global union closure. This offers a separate route for non-lattice families that have one such maximum-core coordinate. The general fifth-degree case remains open.

**Replay:** Lean 4.19.0, built Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `MATHLIB_DIR=/path/to/mathlib bash replay.sh`.
