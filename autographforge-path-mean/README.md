# Seven pinned catalogue claims for claw-free trees

A nontrivial claw-free tree is a path. The following exact invariants, including their transfer to any isomorphic graph, are checked in Lean.

| Invariant on a path with n vertices | Exact value |
| --- | --- |
| Average shortest-path length | (n+1)/3, for n≥2 |
| Diameter | n−1, for n≥2 |
| Distinct-triple triameter | 2(n−1), for n≥3 |
| Independence number | floor((n+1)/2) |
| Three-rainbow domination, single-color convention | n |
| Outer-connected domination | n−2, for n≥4 |
| Roman domination | ceiling(2n/3) |
| Minimum size of a maximal matching | floor((n+1)/3), for n≥2 |

These formulas and the checked small-order arguments settle seven normalized statements:

- [1613–1615](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1613-L1615): average distance from diameter, three-rainbow domination and order.
- [1626](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1626): half the triameter plus one is at most three-rainbow domination.
- [1848](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1848): three times average distance minus three is at most outer-connected domination.
- [1902](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1902): four times independence minus four is at most triameter.
- [2087](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2087): outer-connected domination is at most three times the minimum size of a maximal matching minus one.

The three-rainbow statements use [GraphCalc's single-color convention](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/domination.html#graphcalc.graphs.invariants.domination.three_rainbow_domination_number), not the set-valued variant that allows several colors per vertex. An uncolored vertex would need three distinct neighbors, so every vertex of a path must be colored.

[Distance sum](ExactPathMean.lean) · [Diameter and outer lower bound](ExactPathDiameterOuter.lean) · [Exact outer domination and matching comparison](ExactPathOuterMaximal.lean) · [Rainbow convention](PathSingleRainbow.lean) · [Triameter and independence](PathTriameterExact.lean)

## Four further exact catalogue claims

The restrained domination number of the n-vertex path is n−2 floor((n−1)/3). In any restrained dominating set the omitted vertices occur in adjacent pairs, separated by selected vertices; the two endpoints are selected. Packing each pair with its following selected vertex proves the lower bound, and periodically omitting two vertices out of three attains it. [Lean proof](PathRestrainedExact.lean). This proves [line 1847](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1847) together with the exact minimum maximal matching formula.

The sub-total domination number is max(2, ceil(n/2)) for n≥2, and the edge cover number is ceil(n/2). [Lean proof](PathSubtotalAndCover.lean) proves [lines 1617 and 1618](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1617-L1618) and [line 1920](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1920). Thin terminal paths of orders two and three are included.

## Burning, Havel–Hakimi residue, and three false bounds

- [PathBurningExact.lean](PathBurningExact.lean) checks the known exact burning formula: the least integer k with k²≥n. A radius-r ball contains at most 2r+1 vertices, and the standard square-block schedule attains the bound. This yields [line 1993](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1993) and [line 2063](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2063).
- [PathCliqueBurningRows.lean](PathCliqueBurningRows.lean) proves that the vertex clique cover number is ceil(n/2). The inequality in [line 2166](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2166) holds exactly for 2≤n≤22 or 26≤n≤28; the smallest counterexample is P23.
- [PathAnnihilationExact.lean](PathAnnihilationExact.lean) checks the exact annihilation number ceil(n/2). This settles [1543](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1543), [1548](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1548) and [1675](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1675).
- [PathResidueExact.lean](PathResidueExact.lean) proves the [Havel–Hakimi residue](https://graphcalc.readthedocs.io/en/latest/api/graphs/invariants/local_invariants.html) is floor(n/3)+1 for n≥2. The recursive reduction returns a valid answer, with no invalid-sequence fallback invoked. This proves [line 1820](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1820), with equality exactly when n mod 3 is not 1.
- [PathOuterRoman.lean](PathOuterRoman.lean) disproves [line 2418](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2418) on P18 and classifies all path orders: the largest satisfying orders in residues 0, 1 and 2 modulo 3 are respectively 15, 19 and 26.
- [PathOuterDoubleRoman.lean](PathOuterDoubleRoman.lean) disproves [line 2419](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2419) on every path whose order is divisible by three and at least 18, using the checked double Roman value n on these paths.

The axiom audits use only the standard kernel axioms. These are formal resolutions of the listed catalogue statements, not priority claims about the classical path invariants.

## Exact double Roman domination, Slater, domination, and mean degree

For n≥2 the double Roman domination number is n when n is divisible by three and n+1 otherwise. The lower bound counts charges sent and received. At weight n every charge bound is tight; on a path this forces the periodic labelling (0,3,0), so n must be divisible by three. A periodic labelling with a terminal adjustment gives the upper bound. [Exact value](DoubleRomanPathExact.lean) · [Equality rigidity](DoubleRomanPathRigidity.lean).

Consequently [line 2419](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2419) holds exactly when n≤15 or n≤26 and n is not divisible by three. The smallest failing nontrivial path is P18. Lean also proves [line 1823](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1823) by the Slater lower bound, and [line 2519](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2519) by the exact mean degree 2(n−1)/n and the separate two-vertex case. [Lean proofs](PathDoubleRomanRows.lean).

Finally, domination, independent domination, and the Slater degree-sequence bound all equal ceil(n/3). A closed neighborhood in a path has at most three vertices, and the periodic centers form an independent dominating set. For Slater, the sorted degree sequence gives the matching upper bound. This proves [lines 1540 and 1541](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1540-L1541). [Lean proofs](PathDominationSlater.lean).

## Exact adjacency spectrum

[Lean checks the characteristic polynomial](PathSineSpectrum.lean) by diagonalizing the path's adjacency matrix with sine eigenvectors. In decreasing order, its eigenvalues are 2 cos(jπ/(n+1)), for j=1,…,n. In particular, zero has multiplicity one for odd n and zero for even n. [Verified consequences](PathSpectralRows.lean) prove [line 1897](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1897), [line 2456](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2456) and [line 2464](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L2464). The tight small-order cosine bounds, including the six-vertex case, use exact identities, not a numeric approximation.

## Burning versus total domination

The [bound in line 1990](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1990) is false: the 74-vertex path is a subcubic counterexample. Combining the exact path burning and total-domination formulas, Lean proves that the proposed bound holds on nontrivial paths exactly for n≤73 or 82≤n≤84. [Proof and witness](PathBurningTotal.lean).

## Two-rainbow domination on paths

`PathTwoRainbow.lean` checks the exact formula `floor(n/2)+1` on every nonempty path, using GraphCalc's convention of at most one color per vertex. An uncolored vertex must be interior and have two differently colored neighbors; the uncolored vertices are therefore independent. Alternating the two colors on the occupied positions attains the bound. Claw-free trees are paths, so the file proves the equalities in physical catalogue lines 1567, 1586 (equivalently 1567), and 1587 for nontrivial claw-free trees.

## Exact path Laplacian spectrum

For the path on `N=n+1≥1` vertices, the checked Laplacian characteristic polynomial is
`X · ∏_{k=1}^{N−1} (X − (2−2 cos(kπ/N)))`.
The proof uses the signed vertex-edge incidence matrix `B`. Lean checks every entry of both `BBᵀ` (the path Laplacian) and `BᵀB` (twice the identity minus the adjacency matrix of the path on the edge indices). The rectangular characteristic-polynomial identity gives the extra zero factor. A separate scalar-reflection lemma transforms the previously checked sine spectrum of the smaller path.

- [Entry calculations](PathIncidenceProducts.lean)
- [Laplacian and Gram identities](PathLapMatrices.lean)
- [Scalar reflection of characteristic polynomials](CharpolyScalarReflect.lean)
- [Final factorization](PathLapSpectrum.lean)
- [One- and two-vertex cases; all-orders theorem](PathLapAllOrders.lean)
- [Zero is simple and the nonzero roots lie in (0,4)](PathLapPositive.lean)
- [Root characterization and the largest root](PathLapLargest.lean)

[Transport to all claw-free trees](PathLapClawFree.lean): the full characteristic factorization applies to each claw-free tree, via its path isomorphism.
