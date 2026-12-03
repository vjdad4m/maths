# A connected counterexample to the matching/eigenvalue implication

[Normalized row 5100](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5100)
predicts that a graph with matching number at most `(-12/17) λ_min`
has no four-clique, where `λ_min` is the least adjacency eigenvalue.

Start with a four-clique and attach fourteen leaves to a single clique
vertex. This is connected and retains its four-clique. A matching uses
at most one edge at the chosen vertex and at most one edge in the
remaining triangle, and these two edges can coexist, so its matching
number is 2. Assign value 12 to the chosen vertex, −2 to each of the
other three clique vertices, and −3 to each leaf. The adjacency matrix
maps this nonzero vector to −4 times itself. The smallest eigenvalue
is therefore at most −4, giving `2 ≤ 48/17 ≤ (-12/17) λ_min`.

[CliqueNegativeMode.lean](CliqueNegativeMode.lean) checks the finite
integer eigenvector, lifts the identity to the real matrix, and
verifies the matching, connectedness and clique. The final theorem
uses only the standard kernel axioms.
