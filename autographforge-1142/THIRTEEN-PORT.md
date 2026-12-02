# Thirteen-vertex one-exit pieces: certified lower bound

There are at least **eleven pairwise nonisomorphic** connected planar triangle-free simple graphs on thirteen vertices with one degree-two vertex and all other degrees three. Each occurs as a one-exit induced piece in a connected planar triangle-free cubic graph of order `30m+2` with minimum edge-cover number `16m+1`, for every `m≥1`.

- `ThirteenModels` checks the degree profile, triangle-freeness and connectivity and converts each graph into an attachment kit.
- `ThirteenDrawings` verifies integer-coordinate drawings with the port on the outer boundary.
- `ThirteenDistinct` uses the port-based closed-walk counts of lengths 4, 5 and 6 and the trace of the fourth adjacency-matrix power to separate every pair.
- `ThirteenProfile` counts how many common neighbors the port’s two neighbors have, excluding the port itself: six models have none, four have one, and one has two. These counts describe the verified witnesses, not yet an exhaustive class of graphs.
- `ThirteenSuppression` removes the degree-two port and joins its two neighbors. The eleven witnesses collapse to exactly five cubic cores, with model groups `{0,1,3,5}`, `{2,4}`, `{6,7}`, `{8,9}`, and `{10}`. Explicit relabelings establish equality within groups; the pair of length-3 and length-4 closed-walk traces separates the five cores.
- `ThirteenHamiltonian` constructs a Hamiltonian cycle through the port for each witness. `ThirteenPerfectPairing` checks that deleting any single vertex leaves a perfect matching, expressed as an involution that pairs each surviving vertex with a neighbor.
- `ThirteenGrafts` checks the exact minimum edge cover, the induced embedding, and the unique exit.

The accompanying classification search is not used by these proofs. **Exhaustiveness is not yet formally established.** Build the four modules in the order above after the existing attachment, planar edge-cover and graft-drawing modules. Audited conclusions use only standard Lean axioms.
