# Spectra and single-color rainbow domination of cograph trees

Every nontrivial tree with no induced four-vertex path is a star. In Lean, `StarCographIso.lean` proves this by exhibiting the first four vertices of a longest geodesic if the diameter is at least three. Otherwise a midpoint has eccentricity at most one, and acyclicity rules out edges between leaves.

For a star on `m+2` vertices, `StarCoordinates.lean` decomposes real vertex functions into the center value, the mean of the leaf values, and the zero-sum leaf deviations. `StarAdjCharpoly.lean` uses the decomposition to prove that the adjacency characteristic polynomial is `(X² − (m+1)) X^m`. In particular, the multiplicity of zero is `m`. `StarAdjacencyRows.lean` transfers the result to all nontrivial cograph trees and checks AutoGraphForge physical line **1432** of the catalogue at revision `4d1a8afc99447cacd2328cca20e47b6493e8dbc5`.

`StarSingleRainbow.lean` uses the [GraphCalc single-color-per-vertex convention](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/domination.html). For `k≥2`, every leaf must be colored. The center can be left uncolored exactly when there are at least `k` leaves, since those leaves can then furnish all `k` colors. The minimum weight is therefore `n−1` for `2≤k<n` and `n` for `k≥n`.

## Exact Laplacian spectrum

For a star on `m+2` vertices, the Laplacian has characteristic polynomial `X (X−(m+2)) (X−1)^m`. Thus the largest Laplacian eigenvalue is the order, and the full spectrum includes zero once and one with multiplicity `m`. The same spectrum applies to all nontrivial cograph trees by the classification above.

`StarLapAction.lean` shows that the Laplacian is the identity on leaf deviations. Its remaining two-dimensional block, on the center and the mean leaf value, is the matrix with rows `(m+1,−(m+1))` and `(−1,1)`. `StarMatrixPolynomials.lean` checks its characteristic factorization. `StarLapDegrees.lean` and `StarLapFactorization.lean` identify the explicit matrix with Mathlib's graph Laplacian; `StarLapIso.lean` proves invariance under arbitrary graph relabeling.

`StarLapTransfer.lean` gives the full characteristic polynomial directly for any nontrivial cograph tree. `StarLapCographMax.lean` identifies its largest root as the order. `StarLapCatalogue.lean` then proves the pinned physical rows 1288, 1320, 1345, 1393, 1418, and 1426, relating that root to adjacency nullity, size, and maximum degree. These are six formulations arising from one spectrum theorem.
