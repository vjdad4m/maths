# Eleven-point coverage for MO-490051

This records the **cardinality-weighted** union-closed inequality, not the
unrestricted arbitrary-weight inequality. The question is
[MathOverflow 490051](https://mathoverflow.net/questions/490051/).

| Ground set | Lean-checked result |
| --- | --- |
| At most nine used points | [All families](CardinalityNineComplete.lean), complete replay checked with standard axioms |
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

The score of an element is the sum of the sizes of members containing it,
minus the sum of `size + 1` over members omitting it. The optional upper
scores below use only members in the slice containing the chosen cut point.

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
most three of them can be negative. [The checked frontier](CardinalityElevenSixGapFrontier.lean) leaves
only one or two negative optional scores. A single negative score must
be at least −70; if two are negative, their sum must be at least −56.
The three-negative case is covered by 91 labeled footprints, 16 up to
relabeling.

## Seven ten-element members

[Twelve of the 13 shapes](CardinalityElevenSevenCompleteOutsideLarge.lean)
are proved. The [large-shape analysis](CardinalityElevenSevenLargeBlock.lean) proves
a lower bound of −11 for the total optional upper score and identifies
the only upper pattern attaining a negative total, up to relabeling.
[A separate Lean proof](CardinalitySevenExceptionClose.lean) rules out
that pattern as a counterexample. [The remaining case](CardinalityElevenSevenBandFrontier.lean) has a
nonnegative total, one to four negative optional upper scores, and no
individual score below −193.

## Eight, nine, or ten ten-element members

- [Exactly eight ten-element members](CardinalityElevenEightComplete.lean):
  all six omission profiles.
- [Exactly nine ten-element members](CardinalityElevenNineComplete.lean):
  all three omission profiles.
- [Exactly ten ten-element members](CardinalityElevenTenCoatomsComplete.lean):
  the unique omission profile.

## All eleven ten-element members

- [No triple present](CardinalityElevenAllCoatomsNoTriples.lean):
  the complete branch is checked. The heaviest certificate uses
  separate legality and integer-arithmetic tiles to limit memory use.
- [Two triples sharing one point](CardinalityElevenOverlapBonus.lean):
  the five anchor points gain 82 units before charging disjoint
  members. A counterexample needs at least three nonempty proper
  subsets of their six-point complement, and if there are exactly
  three, all must have size five. This does not close the entire
  overlap case.
  [A checked six-point compatibility bound](CardinalityElevenOverlapForcesFive.lean)
  additionally forces at least one of those disjoint members to have size five.

The general conjecture is still open. The certificates used in these
entries were checked by Lean with only its standard axioms. The audit [restored and checked the last missing nine-point source](CardinalityNineOneSeptOuterSixes.lean),
covering 143 boards with 509 integer certificates. The complete nine-point theorem now replays through its root. The full
ten-point replay has not yet finished. The five-ten-set theorem explicitly takes
the ten-point inequality as a premise.

## Structural results without a ground-set bound

- [Dominated triples and escape credit](CardinalityDominatedTriple.lean): if the third point never occurs without either of the designated pair, one of the pair is a witness. When such escapes do occur, their weights bound the pair's total deficit.
- [All seven nonempty traces](CardinalityTripleTraces.lean): any counterexample must realize every nonempty trace on each triple it contains.
- [Pair trace capacity](CardinalityPairFiberCapacity.lean) and its [dominated tied-block corollary](CardinalityDominatedBlockPair.lean): the same fiber argument extends to larger anchors with few traces meeting exactly one of the chosen pair.

- [Disjoint-member credit](CardinalityTripleDisjointCredit.lean): the combined
  deficit on a member triple is bounded by the sum of `|A|-1` over members
  disjoint from it. In particular, if the triple meets every member of size
  at least two, one of its points is a witness.

The [generic finite coatom atlas](CardinalityFiniteCoatomAtlas.lean) makes
the profile reduction available at any finite order. The tables above still
apply only at the displayed orders.

These are partial criteria, not a proof of the general conjecture. See [CertificateSearch.md](CertificateSearch.md) for the reproducible candidate search and the separate Lean replay.

## Replaying

The next order has a separate [twelve-point frontier](TwelvePointCoverage.md).

Use Lean 4.33.1 and a built Mathlib checkout for that toolchain. From that
Mathlib checkout, run (replace the path with your clone):

```sh
lake env python3 /path/to/maths/union-closed-lefttosolve-cardinality/replay.py \
  CardinalityElevenSixGapFrontier
```

The script starts with a fresh output directory, compiles local imports
serially by default to limit memory use, and reports the checked roots
and their axioms. Point it at `CardinalityTenCompleteStrong` for the
full ten-point replay, which is substantially larger.
