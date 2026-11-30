# Complete local layers at arbitrary rank

Let F be any finite union-closed family. If it contains every k-element
subset of a nonempty local set T, and k is at most one more than half
the size of T (rounded down), then some point of T satisfies the
cardinality-weighted inequality. There is no bound on k or on the
ambient ground set. For example, all four-subsets of a six-point
set force a witness.

For each fixed exterior, the traces are stable under adding any of
the forced sets. Every superset of a trace that is larger than half
of T is then present: if B is such a superset, it is the union of the
k-subsets it contains. Consequently the normalized density of the
trace family at any rank above the middle is at least its density at
any rank at or below the middle. Count pairs in the regular incidence
graph between the two ranks to see this.

The score of a trace is determined by its size and its fixed exterior
size. Its sign is negative at or below the middle and positive above
it. The full cube cancels in aggregate: for each point, pair a subset
missing that point with the subset obtained by adding it. The whole
cube's positive and negative totals are therefore equal. Comparing the
normalized densities transports this balance to the trace family.

An occupied trace family has strict positive aggregate unless it is a
full powerset. The top rank is present; a proper trace misses a set at
or below the middle, since either it lacks the empty set or it contains
the empty set and all ranks above the middle. It follows that the sum
of scores on T is zero exactly when every occupied exterior has a full
powerset of traces.

The formal proof is in `CardinalityRankDensity.lean`,
`CardinalityFullCubeScore.lean`, and `CardinalityCentralRankForcing.lean`.
The five-coatom forcing theorem on five points is outside this general
threshold and is checked separately in
`CardinalityTwoAdditionalLocalForcings.lean`.

## Unequal block sizes

The theorem also holds if the local support is partitioned into
nonempty blocks, each present all-or-nothing in every member, and
the required sets are all unions of k different blocks. The cutoff
counts blocks, but the conclusion uses the original cardinalities.
An extra point in a block contributes only in traces containing
that block; these conditioned traces have nonnegative ordinary
aggregate by the same upper-closure argument. This is checked in
`CardinalityDilatedRankScores.lean` and
`CardinalityTiedRankLayers.lean`. The strict equality result above
is stated for the original single-coordinate theorem.
