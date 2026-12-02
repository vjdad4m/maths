# A cyclic family of nonswappable pseudosimilar pairs

For each integer m ≥ 3, take cliques A and B of order m, match Aᵢ with Bᵢ, and add independent vertices Cᵢ adjacent to Bᵢ and Aᵢ₊₁, with indices modulo m. This is a connected graph on 3m vertices.

Translation of indices is a graph automorphism, so deleting any Aᵢ gives the same unlabeled card. A transposition of two designated vertices is stronger: an automorphism can send Aᵢ to Aⱼ and Aⱼ to Aᵢ if and only if twice their index difference is zero modulo m. Thus for odd m no two distinct A vertices can be swapped despite all being in one orbit; for even m only antipodal pairs can.

An automorphism sending two different A vertices into A preserves the whole A clique: no external vertex is adjacent to two A vertices. Degrees then distinguish B from C. The matching determines the induced index map on B and the links to C determine it there too. The staggered C–A links force this index map to preserve cyclic successor, hence to be a translation. The reverse implication is the half-turn translation.

`RotatingFamily.lean` checks the general result; `RotatingCards.lean` gives a standalone explicit nine-vertex instance. Both use the standard Lean axioms only. This is an alternate family for the already-settled [MO-462989 entry](https://github.com/lefttosolve2/open-math-agents/pull/31836), not a new Left to Solve submission.
