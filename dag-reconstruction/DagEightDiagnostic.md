# Order eight: independent exhaustive diagnostic

The order-seven theorem has a complete Lean kernel replay. **Order eight
does not yet have an independent full kernel replay.** This directory
contains a reproducible C++ enumeration and a separate Lean check of
the published exceptions.

## Reproducing the exhaustive diagnostic

```sh
c++ -O3 -std=c++20 -Wall -Wextra -Werror dag-eight-diagnostic.cpp -o dag-eight
./dag-eight 4
./dag-eight 5
./dag-eight 6
./dag-eight 7
./dag-eight 8
./dag-eight 8 --exact
```

On an x86-64 CPU with BMI2, add `-mbmi2` for direct bit extraction.
The order-eight run uses about 1.4 GB of working memory and no catalogue
download. It enumerates 268,435,456 topological masks, reduces them to
20,286,025 unlabeled DAGs, and finds no two distinct classes with the
same multiset of deleted-card classes. It matches the independently
published [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html)
at each order; at order four it recovers the two known DAG collisions.

A mask records all forward arcs in a topological ordering. Adjacent
incomparable vertices can be swapped, and all linear extensions of a
finite partial order are connected by such swaps: move the first vertex
of one order leftwards in the other, swapping it only with incomparable
vertices, and induct on the remaining suffix. In a forward DAG, adjacent
positions are comparable exactly when there is an arc between them.
Union-find therefore gives the same minimum mask for all representations
of one unlabeled DAG. Each deletion is represented by its canonical
order-seven mask. Equal card multisets necessarily have equal bucket
keys; every pair in a matching bucket is compared by its actual sorted
card masks. No absence-of-collisions assumption is needed.
The optional direct mode sorts all full deck vectors without hashing.
It independently returns `direct_sorted_decks 20286025 exact_deck_pairs 0`.

Order-eight diagnostic output (timing omitted):

```text
topological_masks 268435456 card_classes 243668 graph_classes 20286025
exact_deck_pairs 0 hash_pairs_checked 0 checksum a6c9c5730935f825
```

## Lean scope

`DagTopologicalSwaps.lean` checks the canonicalization principle at
arbitrary order: two forward digraphs are isomorphic exactly when
linked by adjacent swaps that cross no arc. The proof sorts an
isomorphism by swapping adjacent descents and exhibiting a strictly
decreasing weighted rank. This verifies the structural reason for
canonicalizing, not the C++ implementation or its full enumeration.

`DagEightCatalogue.lean` checks that all ten graphs in [the published
order-eight nonreconstructible catalogue](https://users.cecs.anu.edu.au/~bdm/data/nonrecon8.d6)
have explicit directed cycles. It also checks the implication from
the catalogue's **completeness as an explicit premise** to reconstruction
for every eight-vertex DAG. Neither the C++ enumeration nor the
catalogue completeness is asserted inside Lean. The separate
`DagRecognize` theorem already proves that a digraph sharing an
order-eight DAG's deck must itself be acyclic.
