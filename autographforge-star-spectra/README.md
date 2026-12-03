# Spectra and single-color rainbow domination of cograph trees

Every nontrivial tree with no induced four-vertex path is a star. In Lean, `StarCographIso.lean` proves this by exhibiting the first four vertices of a longest geodesic if the diameter is at least three. Otherwise a midpoint has eccentricity at most one, and acyclicity rules out edges between leaves.

For a star on `m+2` vertices, `StarCoordinates.lean` decomposes real vertex functions into the center value, the mean of the leaf values, and the zero-sum leaf deviations. `StarAdjCharpoly.lean` uses the decomposition to prove that the adjacency characteristic polynomial is `(X² − (m+1)) X^m`. In particular, the multiplicity of zero is `m`. `StarAdjacencyRows.lean` transfers the result to all nontrivial cograph trees and checks AutoGraphForge physical line **1432** of the catalogue at revision `4d1a8afc99447cacd2328cca20e47b6493e8dbc5`.

`StarSingleRainbow.lean` uses the [GraphCalc single-color-per-vertex convention](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/domination.html). For `k≥2`, every leaf must be colored. The center can be left uncolored exactly when there are at least `k` leaves, since those leaves can then furnish all `k` colors. The minimum weight is therefore `n−1` for `2≤k<n` and `n` for `k≥n`.

## Exact Laplacian spectrum

For a star on `m+2` vertices, the Laplacian has characteristic polynomial `X (X−(m+2)) (X−1)^m`. Thus the largest Laplacian eigenvalue is the order, and the full spectrum includes zero once and one with multiplicity `m`. The same spectrum applies to all nontrivial cograph trees by the classification above.

`StarLapAction.lean` shows that the Laplacian is the identity on leaf deviations. Its remaining two-dimensional block, on the center and the mean leaf value, is the matrix with rows `(m+1,−(m+1))` and `(−1,1)`. `StarMatrixPolynomials.lean` checks its characteristic factorization. `StarLapDegrees.lean` and `StarLapFactorization.lean` identify the explicit matrix with Mathlib's graph Laplacian; `StarLapIso.lean` proves invariance under arbitrary graph relabeling.

`StarLapTransfer.lean` gives the full characteristic polynomial directly for any nontrivial cograph tree. `StarLapCographMax.lean` identifies its largest root as the order. `StarLapCatalogue.lean` then proves the pinned physical rows 1288, 1320, 1345, 1393, 1418, and 1426, relating that root to adjacency nullity, size, and maximum degree. These are six formulations arising from one spectrum theorem.

## Complementary Laplacians and complete joins

For any finite simple graph on `N` vertices, `L(G)+L(Gᶜ)=NI−J` where `J` is the all-ones matrix. `LapComplement.lean` checks the identity and its action on zero-sum vectors in the complement's kernel. `LapOrderBound.lean` uses positivity of the complement Laplacian to show that no Laplacian eigenvalue exceeds `N`. If every cross edge is present between two nonempty parts, a vector constant on either part and with total sum zero attains eigenvalue `N`. `LapJoinOrder.lean` checks this sharp case for arbitrary edges inside the two parts.

`LapOrderConverse.lean` also proves necessity: if the order is a Laplacian eigenvalue, an associated nonzero vector is zero-sum and is killed by the complement Laplacian. If the complement were connected, that vector would be constant, hence zero. Consequently, for a nonempty graph the order is attained exactly when the complement is disconnected (equivalently, the original graph has a complete cross join).

[The standalone equivalence theorem](LapOrderEquality.lean) assembles both directions for every nonempty graph using a reachable-set cut in the complement. It includes the one-vertex case.

[Dimension of the order eigenspace](LapOrderMultiplicity.lean): its vectors are exactly the zero-sum vectors in the complement Laplacian kernel. The dimension is one less than the number of complement components, by rank-nullity for the sum functional on that kernel.

[Interior eigenspace reflection](LapSpectrumReflection.lean): for a spectral value other than zero or the graph order, reflection about half the order preserves the whole eigenspace when taking the complement. This follows because every eigenvector for a nonzero eigenvalue has total sum zero.

[Algebraic multiplicities](LapAlgebraicMultiplicity.lean): equality with eigenspace dimensions follows from the real Hermitian spectral theorem. In particular, the characteristic-polynomial root at the order has multiplicity one less than the number of complement components, and the interior reflection preserves algebraic multiplicity.

[Degree from the Laplacian spectrum](LapLargestRoot.lean): at a vertex of positive degree d, some Laplacian root is at least d+1. If all roots are below 4 then maximum degree is at most 2. Thus [physical row 5029](LapDegreeThreshold.lean) and [physical row 5025](LapDegreeThresholdClique.lean) hold at AutoGraphForge revision 4d1a8afc99447cacd2328cca20e47b6493e8dbc5.

[Exact strict threshold at 4](LapFourStructure.lean): all Laplacian roots are strictly below 4 exactly when all degrees are at most two and there is no nonempty bipartite union of components with ambient degree two at every vertex. The proof writes the energy gap as squared sums on edges plus degree-defect terms and characterizes every eigenvector at the endpoint.

[Connected and tree cases](TreeLapThresholdPath.lean): among finite trees every Laplacian eigenvalue is below four exactly for paths, including a one-vertex path. The endpoint condition for a connected graph is exactly degree two everywhere and bipartiteness, provided degrees are at most two.

[Gap above four for connected graphs](LapConnectedGap.lean): if the largest Laplacian root exceeds 4, it is at least 25/6. A connected graph of order at least five with degree three contains the five-vertex fork; its checked test vector (6, -2, -2, -3, 1) has energy 225 and squared norm 54. An injective edge-preserving map transports this Rayleigh lower bound without requiring an induced subgraph.

[Global gap](LapGlobalGap.lean): connectivity is not required. Restrict a largest-root eigenvector to a connected component on which it is nonzero, show the host spectral bound still bounds that component, and apply the connected result. Thus no finite simple graph has largest Laplacian root strictly between 4 and 25/6.

[Sharp global gap](LapGlobalSharpGap.lean): the exact least possible largest Laplacian root above 4 is the unique root above 4 of `x³ − 7x² + 13x − 5` (approximately 4.17008649). The five-vertex fork attains it. The cubic is strictly increasing above four, and the proof obtains it by eliminating the five eigenvector coordinates rather than relying on a numerical spectrum.

[All extremizers](LapEndpointComponentClassification.lean): a connected graph attains the endpoint exactly when it is a five-vertex fork or that fork with its two short leaves joined. An extra edge between unequal extended eigenvector coordinates increases the Rayleigh quotient strictly. In a disconnected graph, at least one component must be one of the two extremizers, and all other components must either be extremizers or have spectrum at most four. [Component roots](LapComponentRoots.lean) proves independently that a root of a graph Laplacian is precisely a root of some connected component Laplacian.

[Second gap, rational bound](LapGlobalSecondRationalGap.lean): if the largest Laplacian root strictly exceeds the first endpoint, it is at least 59/14. For a connected graph of maximum degree at most three, a fork either exhausts the graph up to its two allowed forms or extends by one of ten checked extra edges. Nine test vectors give the stronger bound 17/4; extending the fork's long arm gives the vector (100, -31, -31, -59, 31, -10), with energy 69384 and norm squared 16464.

[Sharp second gap](LapGlobalSecondSharpGap.lean): the next possible largest root after the first endpoint is the unique root above four of `x³ − 6x² + 8x − 2` (approximately 4.21431974). The fork with its long arm extended by one edge attains it. The exact eigenvector replaces the rational witness for that one obstruction; all nine other obstructions still give roots at least 17/4.

[All second-endpoint extremizers](LapSecondEndpointComponents.lean): exactly two connected graphs reach the second endpoint, up to relabeling: the long fork and the long fork with its two short leaves joined. A disconnected graph achieves it precisely when at least one component is an extremizer and each other component is either an extremizer or has largest root at most the first endpoint.

[Joining nonadjacent twins](LapTwinEdgePreservation.lean): for any finite simple graph, joining distinct vertices with the same open neighborhood leaves the largest Laplacian root unchanged whenever it exceeds their degree plus two. The Laplacian increment is a rank-one matrix along their contrast vector, which is an eigenvector of the original Laplacian. This provides a reusable reason why joining the two short leaves preserves both fork endpoints.

## Crossing-free drawings below four

[Planarity from the spectral threshold](LapThresholdPlanarity.lean) gives an explicit straight-line drawing whenever every Laplacian root is below four. It also proves planarity directly for every graph of maximum degree at most two. In each connected component, Lean constructs a path or cyclic order. Its vertices are placed at parabola points in that order, with a disjoint horizontal interval for each component. The factorization of the three-point determinant proves that each edge meets no other vertex and that distinct open edges do not cross. No graph-planarity oracle is assumed.

[Catalogue consequences](LapThresholdPlanarRows.lean) checks physical rows [5024 through 5030](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5024-L5030) of the pinned AutoGraphForge list (5025 and 5029 are the earlier wrappers). Row 5030 is expressed for nonempty graphs, where a largest eigenvalue exists; the empty graph has no Laplacian eigenvalues.

[Twice the adjacency radius for bipartite graphs](LapAdjacencyRadiusBound.lean): every adjacency eigenvalue `a` of a bipartite graph satisfies `2|a| ≤ λmax(L)`. This settles [AutoGraphForge physical row 5022](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5022), since a tree is bipartite. For arbitrary graphs, `−2a ≤ λmax(L)` follows from nonnegativity of the signless Laplacian energy. A bipartition reflects adjacency roots across zero, giving the absolute-value bound.

[Equality in the bipartite radius bound](BipartiteSpectralEquality.lean): a connected bipartite graph has largest Laplacian eigenvalue exactly twice the adjacency spectral radius if and only if it is regular. An extremizing adjacency eigenvector must alternate across every edge, and connectedness makes every coordinate nonzero, forcing the same degree at each vertex. [The tree corollary](TreeLaplacianRadiusStrict.lean) makes the bound strict for all trees on at least three vertices.

[Two-mode refinement](BipartiteTwoModeCompression.lean): with a normalized adjacency eigenvector `x` of nonzero eigenvalue `a`, let `d = ∑ᵢ degree(i) xᵢ²` and `b = ∑ᵢ sign(i) degree(i) xᵢ²`, with opposite signs on the two color classes. The Laplacian restricted to the span of `x` and its color-sign flip has matrix `[[d−a,b],[b,d+a]]`. Hence `λmax(L) ≥ d + √(a²+b²)`. [The improvement theorem](BipartiteTwoModeImprovement.lean) checks `d ≥ |a|` and that the bound strictly improves on the one-mode bound `d+|a|` whenever `b ≠ 0`. These proofs use only the standard kernel axioms and assume no connectedness.

[Equality forces constant degree in each part](BipartiteTwoModeEqualityForward.lean) for a positive eigenvalue and an adjacency mode with no zero coordinates. When the compressed Rayleigh bound is attained, the maximizing combination is an eigenvector of the full Laplacian. None of its two color-dependent scaling factors vanish, so the coordinate equations force equal degrees at any pair of vertices of the same color. This establishes the necessary direction, not the converse.

[Sharpness of the two-mode bound](BipartiteTwoModeEquality.lean): for a strictly positive normalized adjacency eigenvector of positive eigenvalue, the refined bound is an equality exactly when degrees are constant separately on the two sides. In the converse, constant degrees make the two-dimensional span invariant. The maximizing Laplacian eigenvector becomes strictly positive after applying the color signs. The resulting signless eigenvector certifies the spectral upper bound by comparing the maximum coordinate ratio of any competing eigenvector.

[Coloring-based bounds on the adjacency spectral radius](ColorModeConsequences.lean): a proper three-coloring forces `λmax(L) ≥ 3ρ(A)/2`; a proper four-coloring forces `λmax(L) ≥ 4ρ(A)/3`. These follow from the real centered-color-vector bound and the fact that the largest root of a nonnegative symmetric adjacency matrix dominates the moduli of all roots. Lean proves the coloring statements directly. For the planar row 5017, the independent four-color theorem supplies the coloring classically; this repository does not formalize that import.

For a connected bipartite graph with an edge, Lean also constructs a strictly positive normalized adjacency eigenvector at the spectral radius. Thus the two-mode equality criterion applies to every such graph and is not conditional on being given a positive mode.

[Equality restrictions for the coloring bound](ColorModeEqualityDivisibility.lean): if a connected graph with a proper `k`-coloring attains `kρ(A)=(k−1)λmax(L)`, it is regular and every vertex has the same number `q` of neighbors in each other color class. In particular its degree is `(k−1)q` and its top Laplacian root is `kq`. Lean obtains this by showing that all centered color vectors must individually attain the Rayleigh upper bound. These are necessary conditions; a graph with those neighbor counts can still have an additional Laplacian eigenvalue above `kq`.
