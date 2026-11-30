# Eleven-point coverage for MO-490051

This records the **cardinality-weighted** union-closed inequality, not the
unrestricted arbitrary-weight inequality. The question is
[MathOverflow 490051](https://mathoverflow.net/questions/490051/).

| Ground set | Lean-checked result |
| --- | --- |
| At most ten used points | [All families](CardinalityTenCompleteStrong.lean), previously checked; missing source restored; full fresh-checkout replay pending |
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

## Five ten-element members

The [complete Lean reduction](CardinalityElevenFiveDoneIfTen.lean) proves
all eleven-point families with exactly five ten-element members from the
ten-point inequality. Lean verified all 46 ordinary shapes and all 28
exceptional upper-membership patterns. Three of the latter use the
ten-point theorem to locate a witness below a cut and an exact integer
certificate to control that witness above the cut.

## Six ten-element members

[Twenty-three of the 24 shapes](CardinalityElevenSixCompleteOutsideLarge.lean)
are proved. In the remaining large shape, [the five optional upper scores
sum to a nonnegative value](CardinalityElevenSixLargeBlock.lean), and at
most three of them can be negative. [The checked frontier](CardinalityElevenSixOneTwoFrontier.lean) leaves
only one or two negative optional scores. Zero negative scores lift the
ten-point theorem directly; the three-negative case is covered by 91
labeled footprints, 16 up to relabeling.

## Seven ten-element members

[Twelve of the 13 shapes](CardinalityElevenSevenCompleteOutsideLarge.lean)
are proved. The [large-shape analysis](CardinalityElevenSevenLargeBlock.lean) proves
a lower bound of −11 for the total optional upper score and identifies
the only upper pattern attaining a negative total, up to relabeling.
[A separate Lean proof](CardinalitySevenExceptionClose.lean) rules out
that pattern as a counterexample. [The remaining case](CardinalityElevenSevenFrontier.lean) has a
nonnegative total and one to four negative optional upper scores.

The general conjecture is still open. The certificates used in these
entries were checked by Lean with only its standard axioms. The audit [restored and checked the last missing nine-point source](CardinalityNineOneSeptOuterSixes.lean),
covering 143 boards with 509 integer certificates. The full ten-point
replay has not yet finished. The five-ten-set theorem explicitly takes
the ten-point inequality as a premise.
