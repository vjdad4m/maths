# Twelve-point proof frontier for MO-490051

These results concern the **cardinality-weighted** inequality. None
claims the full twelve-point case or the unrestricted conjecture.

| Number of eleven-element members | Checked omission profile |
| --- | --- |
| Eight | [Eight singleton cores and a tied four-point core](CardinalityTwelveEightTiedFour.lean) |
| Seven | [Seven singleton cores and a tied five-point core](CardinalityTwelveSevenTiedFive.lean) |
| Seven | [Seven singleton cores and a tied four-point core with one attached point](CardinalityTwelveSevenTiedFourPlus.lean) |
| Seven | [Six singleton cores, a tied four-point core and a separate singleton with one attached point](CardinalityTwelveSevenTiedFourSeparate.lean) |

The [finite coatom atlas](CardinalityFiniteCoatomAtlas.lean) associates
any eligible family to an omission profile. In each linked theorem,
all union-closed families with that profile and no nonempty member of
size below three are covered. A singleton or pair gives a witness
without a profile certificate.

The [twelve-bit checker](CardinalityTwelveLPFast.lean) verifies the
rank of every mask and the exact signed integer arithmetic. Slot
checks are split into sixteen tiles of 256 masks, independently of
the LP search. Lean accepts the linked roots with only its standard
axioms.

For the previous order, see [the eleven-point frontier](ElevenPointCoverage.md).
