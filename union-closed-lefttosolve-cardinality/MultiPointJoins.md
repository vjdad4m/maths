# Joining families on multiple shared points

The [one-point result](OnePointJoins.md) does not transfer unchanged to
untied overlaps. [An explicit Lean-checked example](CardinalityUntiedJoinCounterexample.lean)
uses two union-closed factors sharing exactly two points. At the
chosen shared point, the first factor has weighted score +4 and
ordinary balance zero. Its weighted score in the join is -9.
This is a failure of witness transfer, not a counterexample to the
existence of some weighted witness.

The following two independent mechanisms do extend the result.

## Tied shared block

[The tied-block theorem](CardinalityTiedSharedBlock.lean) allows an
overlap of arbitrary size when every member of either factor contains
the entire block or none of it. A point of that block with both
ordinary and weighted balance in one factor keeps both balances in
the join.

The proof contracts all but one of the tied points. Contraction is
injective, commutes with joins, and leaves ordinary balance unchanged.
Restoring the block adds its deleted size to each positive
contribution. [The one-point argument with this nonnegative bonus](CardinalitySharedPointProductWitness.lean)
pays for the resulting score.

[The generator corollary](CardinalityGeneratedTiedBlock.lean)
applies to any leaf generator attached through a nonempty tied block.
Every point in that block is a witness.

## Untied shared block with a frame

[The framed completion theorem](CardinalityUntiedFramedJoin.lean)
allows partial shared traces. A point s can be inserted with a
compatible completion in the first factor: preserve all the other
shared bits, change only the left exterior by a fixed injective
extension, and never delete an old exterior point. All assumptions
are on the first factor and the separation of the two exteriors.
This gives a size-increasing injection from members omitting s to
members containing s in the full join.

## Trace interpretation

[The arbitrary-anchor identity](CardinalityPointTraceDecomposition.lean)
writes the score at each point as a sum over exterior fibers. Each
fiber contributes its weighted trace score plus its exterior size
times its ordinary trace balance. If an anchor belongs to the family
then every occupied fiber contains the full trace. This identity does
not require factorization of the original family.
