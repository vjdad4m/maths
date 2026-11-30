# Arbitrary-order weighted witnesses by majority and completion

These are sufficient conditions for the cardinality-weighted
inequality in MO-490051, not a proof for every union-closed family.

1. [Strict-majority family](CardinalityStrictMajorityLayer.lean).
   If every nonempty member contains strictly more than half the
   ground set, a point of maximum incidence simultaneously has
   nonnegative ordinary and cardinality-weighted balance. Union
   closure is not needed. The proof counts incidences, and the
   integer surplus covers the possible empty member.

2. [Majority generator factor](CardinalityGeneratedMajorityFactor.lean).
   For separated generators, one nonempty factor with strict-majority
   nonempty generators supplies a witness for the whole generated
   family. The other factor can be arbitrary.

3. [Majority traces on a member](CardinalityMajorityTraces.lean).
   If every nonempty trace on a nonempty member U occupies strictly
   more than half of U, there is a witness in U. No factorization is
   needed: every member disjoint from U is paired with its completion
   by union with U, and every other touching member has positive block
   score.

4. [Distinct negative completions](CardinalityBadTracePairing.lean).
   Even small traces may be present. If the members with negative
   aggregate score on U have distinct completions A ∪ U, the same
   pairing works. Equivalently, any counterexample must contain, for
   each nonempty member U, two distinct negative members with the
   same footprint outside U.

For separated triple generators, see
[the full arbitrary-order proof for that class](TripleIntersectionStructure.md).


[Completion budgets](CardinalityCompletionBudget.lean) allow multiple
negative members in one outside fiber: their combined deficit may be
paid by the full completion. The sum of the fiber totals is exactly
the aggregate score on the anchor. Consequently, any counterexample
has a genuinely negative fiber at every nonempty member anchor.

[Even half-layers](CardinalityHalfLayerBudget.lean) give a separate exact
sufficient condition. On a ground set of size 2k containing its full
member, each half-size member costs k, each larger proper member earns
at least k+3, and the full member after paying for an optional empty
member earns 2k(2k-1).

[Private generator markers](CardinalityPrivateGeneratorWitness.lean)
give a witness at a selected point when the generators omitting it can
each be recognized by a private marker outside an adjoined generator.
If every generator has a private point, every used point is a weighted
witness. [A sufficient overlap bound](CardinalitySparseGeneratorOverlap.lean)
requires the sum of a generator’s pairwise overlap sizes to be smaller
than the size of that generator. This allows one-point intersections.
