# Prior computational coverage at order eight

[McKay’s 2022 paper, §4](https://ajc.maths.uq.edu.au/pdf/83/ajc_v83_p448.pdf#page=5) exhaustively examined all loopless digraphs on eight vertices. The author's [complete exception file](https://users.cecs.anu.edu.au/~bdm/data/nonrecon8.d6) contains the five nonreconstructible pairs. Reading the digraph6 records in file order gives the following 0-based cycle witnesses; each triple means the first vertex points to the second, the second to the third, and the third to the first.

| Line | Directed cycle |
| ---: | :--- |
| 1 | 0, 1, 2 |
| 2 | 0, 1, 4 |
| 3 | 0, 1, 2 |
| 4 | 0, 1, 2 |
| 5 | 0, 1, 3 |
| 6 | 0, 1, 3 |
| 7 | 0, 1, 3 |
| 8 | 0, 1, 3 |
| 9 | 0, 2, 7 |
| 10 | 0, 1, 7 |

Consequently the published computation already implies that all order-eight
DAGs have unique full deletion decks, including among arbitrary loopless
comparison digraphs. At this order loops in a comparison would survive
some deletion, so permitting loops does not alter this implication.

The table is a direct audit of the published exception data, not a Lean
formalization of McKay's exhaustive classification. The proofs in this
directory instead replay explicit kernel certificates on their stated
subclasses and do not assume the published enumeration as an axiom.
