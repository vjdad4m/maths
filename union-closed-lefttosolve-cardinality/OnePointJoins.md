# Witnesses survive a one-point join

The two factors need not live on completely disjoint supports.
The [general join theorem](CardinalitySharedPointProductWitness.lean)
shows that if their supports share at most one point s, and s has
both nonnegative ordinary and cardinality-weighted balance in one
factor, both balances remain nonnegative after taking all unions of
one member from each factor. The other factor is unrestricted.

For each factor, erase s. An exterior footprint may be forced
absent, forced present, or compatible with both choices of s. The
[footprint identity](CardinalitySharedPointFootprints.lean) cancels
the third kind exactly. The [join classification](CardinalitySharedPointUnionStatus.lean)
identifies the forced-absent pairs and gives enough forced-present
pairs. Since the exterior supports are disjoint, their cardinalities
add, and the two input balances pay the two terms of the joined cost.

[The application to generators](CardinalityGeneratedSharedPoint.lean)
shows that any nonempty generator whose overlap with the union of
all other generators has size at most one gives a weighted witness.
In the one-contact case, the contact point itself is a witness.
One-point intersections elsewhere do not matter. [A mean-overlap criterion](CardinalityMeanGeneratorOverlap.lean)
forces such a generator whenever the ordered overlap sum is below
twice the number of generators. For multiple shared points and a
limit of the one-point argument, see [multi-point joins](MultiPointJoins.md). In a different
direction, any [separated component with a common point or a triple
component on at most five points](CardinalityGeneratedTripleComponent.lean)
gives a witness, independent of the size of the remaining ground set.

The ordinary balance hypothesis cannot in general be dropped.
[A checked example](CardinalitySharedPointBalanceExample.lean) has a
weighted score of +1 and ordinary balance -1 at a point before
joining; even a disjoint union-closed factor changes its weighted
score to -1.

These are arbitrary-order sufficient conditions, not a solution of
unrestricted MO-490051.
