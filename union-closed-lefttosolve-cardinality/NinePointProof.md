# The cardinality-weighted union-closed inequality on at most nine points

`CardinalityNineComplete.lean` states the result for arbitrary finite types
with decidable equality. Let `F` be a finite union-closed family with a
nonempty member, and suppose `(F.biUnion id).card ≤ 9`. Then there is a point
`x` such that

[
sum_{Ain F,,xin A}|A|
;ge;
sum_{Ain F,,x
otin A}(|A|+1).
]

This is the nine-point boundary case of [MathOverflow 490051](https://mathoverflow.net/questions/490051/),
not a resolution of the unrestricted conjecture.

## Proof structure

1. Families with at most eight used points use the previous theorem.
   A singleton or a pair in the family also gives a witness directly.
   At nine points, separate reductions cover at most one eight-set,
   at most one seven-set, no six-set, and no five-set.
2. If the coatom omitting a point is missing, some other point must be
   omitted whenever it is omitted. More generally, the points forced
   to be omitted form a preorder. Its minimal nonempty classes are
   pairwise disjoint; assign each point to a minimal class it forces.
   If a set omits any point in a resulting block, it omits the whole
   core of that block. Singleton cores correspond exactly to present
   coatoms.
3. Sorting the pairs (core size, number of assigned leaves) gives 153
   candidate profiles when there are at least two coatoms.
   `CardinalityNineCompleteAtlas.lean` checks that the list is covered:
   107 profiles by direct score bounds or unavailable ranks, four by
   reducing to the eight-point theorem, and 42 by linear certificates.
4. A linear certificate is a nonnegative integer combination of valid
   rows. The rows express the union implications, required sets,
   necessary rank counts, or the assumption that every point has
   negative score. The combined upper bound is checked against an exact
   lower bound using the fact that membership variables are binary.
   Some certificates split on membership; the largest symmetric cases
   split on a full orbit and verify each relabeling.

The optimizer only proposes certificate data. Lean checks the integer
arithmetic, every permitted row, the branch coverage, and the transport
from actual families. Solver output and floating-point arithmetic are not
assumptions of the final theorem.
