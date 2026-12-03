# The twelve-point omission profile with nine singleton cores and one tied triple

This proves one full omission profile for MathOverflow 490051's cardinality-weighted union-closed inequality. Given a union-closed family of subsets of a twelve-point universe with ordered omission shape
`[(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0)]`,
there is a point for which the sum of the cardinalities of members containing it is at least the sum of one plus the cardinalities of members omitting it.
The nine singleton cores can each be omitted independently in the sense that their complementary eleven-sets are all members. The three points in the final core must occur together or be omitted together. There are no peripheral points in this profile. This is not a theorem for all twelve-point families.

[The exported theorem](CardinalityTwelveNineTiedThree.lean) covers singleton and two-element members via existing general theorems. In the remaining case, it splits on whether the family has a three-element member using only the nine singleton-core points. The absent branch rules out all 84 such masks; in the present branch a permutation of the nine singleton points sends one present mask to a fixed representative. The proof checks each orbit hypothesis and each of 31 integer certificates, rather than trusting the numerical search that proposed them. The semantics of the certificate tree are in [CardinalityFiniteOmissionProofTree.lean](CardinalityFiniteOmissionProofTree.lean). The two subtrees are in the modules with prefixes `CardinalityTwelveNineTiedThreeNoCoreTriples` and `CardinalityTwelveNineTiedThreeCoreTriple`.

Replay with Lean 4.33.1 from an already built matching Mathlib checkout:

```sh
lake env python /path/to/maths/union-closed-lefttosolve-cardinality/replay.py CardinalityTwelveNineTiedThree
```

The exported theorem is audited against `propext`, `Classical.choice`, and `Quot.sound` only.
