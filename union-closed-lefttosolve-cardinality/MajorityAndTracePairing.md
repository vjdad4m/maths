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
