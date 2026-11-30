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

[All twenty-four profiles are checked](CardinalityElevenSixComplete.lean).
The last large-block profile uses an exact proof tree. The earlier
[finite frontier and score bounds](CardinalityElevenSixGapFrontier.lean)
are retained as structural results.

## Seven ten-element members

[All thirteen profiles are checked](CardinalityElevenSevenComplete.lean).
The large block is closed by a guarded integer certificate. The
[earlier bound on optional scores](CardinalityElevenSevenLargeBlock.lean)
and the [exceptional upper pattern](CardinalitySevenExceptionClose.lean)
remain available as separate structural results.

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
  [The transport theorem](CardinalityElevenOverlapTransport.lean) sends
  the two triples and that disjoint five-set to masks 7, 25, and 992,
  reducing the arbitrary-label case to one conditional certificate.
  The [full-coatom dispatch](CardinalityElevenNoSingleOverlapTransport.lean)
  handles the relabeling for this case and for an isolated member triple.
  The two remaining numerical roots still need a full Lean replay.
  The normalized [branch with a disjoint triple](CardinalityElevenOverlapDisjointTriple.lean)
  is checked. The [branch with neither a disjoint triple nor a disjoint
  quartet](CardinalityElevenOverlapOnlyFivesSound.lean) is also checked.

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

- [Overlap across arbitrary ground sizes](CardinalityOverlapGeneralBonus.lean):
  if all coatoms are present and two member triples share one point, let
  `d ≥ 2` be the number of points outside their union. A counterexample
  must have at least `⌈(27 + d(d+4))/(5d)⌉` nonempty proper members
  entirely in the outside set. The bound assumes no nonempty member
  has size below three, since those cases already have a witness.
  A [rank-sensitive bound](CardinalityOverlapCoatomRankTradeoff.lean)
  separates the contribution of proper disjoint members of size `d−1`
  from the smaller ones.
  The score bound also works with missing outside coatoms: if the
  five anchor coatoms are present, each selected outside coatom still
  contributes `d+4` to the same 22-unit baseline.

- [Triple systems without one-point intersections](TripleIntersectionStructure.md):
  in any order, the three-element members partition into isolated triples,
  four-point blocks, or books whose pages share a pair. The number of
  triples is at most the number of points they use. If equal, the
  blocks are complete and have four points each.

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
