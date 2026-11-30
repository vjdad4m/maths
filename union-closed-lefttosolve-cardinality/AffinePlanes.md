# Fourteen binary affine planes force a weighted witness

Suppose a finite union-closed family contains all 14 affine planes
of a three-dimensional binary affine space on eight distinct
coordinates. Then at least one of the eight has nonnegative
cardinality-weighted score, with no bound on the ambient ground
set. The same result holds when the eight coordinates are
nonempty indivisible blocks of arbitrary unequal sizes. The score
still uses the original set cardinalities.

This criterion does not require private points. It does not follow
merely by finding eight four-sets on a six-set: a six-set in this
design contains exactly three planes.

## Proof idea

Every set of size at least six is the union of the planes it
contains. So a local trace of size (s) forces each superset of
size (t\ge\max(s,6)). By counting inclusion edges in both
directions, the density of size-(s) traces cannot exceed the
density at rank (t).

Joining a single plane to a smaller trace also defines a
biregular incidence relation from each of ranks one, two and three
to rank five. The left and right degrees are respectively (7,1),
(8,4) and (6,6). These three checks supply the corresponding
density comparisons with rank five.

The comparisons certify both the ordinary and weighted aggregate
balances on every trace family stable under joining the planes.
If the empty trace is present, ranks six through eight are full,
which pays for its negative contribution. These local balances
lift to arbitrary ambient traces, and the ordinary conditional
balance pays for any extra points in tied blocks.

The only finite checks are the incidence degrees and the covering
property on eight coordinates. The proof does not enumerate
families, and the ambient order is unrestricted. The Lean main
declarations are `cardinalityWeighted_binary_affine_planes` and
`cardinalityWeighted_binary_affine_tied_planes`.
