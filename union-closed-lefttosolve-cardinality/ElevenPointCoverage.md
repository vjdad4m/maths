# Eleven-point coverage for MO-490051

This records the **cardinality-weighted** union-closed inequality, not the
unrestricted arbitrary-weight inequality. The question is
[MathOverflow 490051](https://mathoverflow.net/questions/490051/).

| Ground set | Lean-checked result |
| --- | --- |
| At most ten used points | [All families](CardinalityTenCompleteStrong.lean) |
| Exactly eleven used points | [All families with zero through four ten-element members](CardinalityElevenFourCoatom.lean) |
| Exactly eleven used points | [At least ten ten-element members and at most three five-element members](CardinalityElevenTenCoatomsThreeFives.lean) |
| Exactly eleven used points | [No five-element members and at least five ten-element members](CardinalityElevenNoFiveFiveCoatoms.lean) |
| Exactly eleven used points | [Exactly one five-element member and at least eight ten-element members](CardinalityElevenUniqueFiveEightCoatoms.lean) |
| Exactly eleven used points, all five-element members contain a common four-set | [At least ten ten-element members](CardinalityElevenFourCore.lean); [at least six five-element members, without a ten-set count assumption](CardinalityElevenFourCoreSixQuintics.lean) |

The low-ten-set proof labels the coordinates by the minimal ways they
can be omitted. Small checked integer constraints reject most resulting
profiles. A large omission block with two optional coordinates lifts
the ten-point theorem directly. With three optional coordinates,
the same argument leaves a single upper-membership pattern up to
permutation; [that pattern has a separate exact certificate](CardinalityElevenCubeClosed.lean).

In the dense proof, triples outside every five-set form a family
with even pairwise intersections. Its four-sets form a packing:
a shared triple would produce a five-set containing both. For
three quintics the seven Venn regions normalize the remaining
profiles, where checked integer inequalities pay for the inner
sets. The higher rank members provide the required credit.

These results do not settle the remaining eleven-point cases or the
general problem.

## Five ten-element members

The [large-block reduction](CardinalityElevenFiveCubeAtlas.lean) leaves
28 upper-membership patterns up to permutation. Six are [excluded by
checked certificates](CardinalityElevenFiveCubeCheckedPatterns.lean).
These do not yet give a theorem for every family with five ten-element
members.

The [lower-witness lemma](CardinalityElevenLowerWitness.lean) adds a
constraint for future work: any counterexample must have an element
whose score is negative among members meeting the chosen point but
nonnegative among the members avoiding it.
