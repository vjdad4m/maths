# The twelve-point omission profile with eight singleton cores and two tied pairs

This is one full omission profile for [MathOverflow 490051](https://mathoverflow.net/questions/490051)'s cardinality-weighted union-closed inequality. Let a union-closed family of subsets of a twelve-point universe have omission shape
`[(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0),(2,0)]`.
There is a point such that the sum of the cardinalities of the members containing it is at least the sum of one plus the cardinalities of the members omitting it.

The eight singleton cores can each be omitted independently: their complementary eleven-sets are members. Both points in either tied pair occur together or are omitted together. The encoding has no peripheral points. This result is not a classification of all twelve-point families.

[The theorem statement](CardinalityTwelveEightTwoTiedPairsCompleteProfile.lean) handles singleton and two-element members by general lemmas. Otherwise, a finite case tree uses symmetry among the eight singleton classes and the two tied pairs, then rules out each of 649 terminal cases by integer arithmetic. Lean checks the orbit maps, each terminal certificate, and the assembly of the entire case tree. The optimization software that found the certificates is not trusted by the proof.

## Replay

From a built Mathlib checkout for Lean 4.33.1:

```sh
lake env python3 /path/to/maths/union-closed-lefttosolve-cardinality/check-twelve-two-pairs.py
```

The driver combines the numbered archive parts, verifies the SHA-256 manifest, and replays all 2,260 local theorem dependencies in order. Add `--list-only` to validate the archive and inspect the dependency order without running Lean. Generated sources are included in the archive, so replay does not run a search or require a linear-program solver.

The exported theorem prints its axiom dependencies: `propext`, `Classical.choice`, and `Quot.sound`.
