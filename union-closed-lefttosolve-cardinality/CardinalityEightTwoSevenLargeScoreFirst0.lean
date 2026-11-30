import CardinalityEightTwoSevenLargeScoreFirst0Part0
import CardinalityEightTwoSevenLargeScoreFirst0Part1
import CardinalityEightTwoSevenLargeScoreFirst0Part2
import CardinalityEightTwoSevenLargeScoreFirst0Part3
import CardinalityEightTwoSevenLargeScoreFirst0Part4

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst0 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 63 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 63 b c d = true) : sourceOfScore [63,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 63 < x → 95 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 126
  · exact certifiedHigh0_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 189
  · exact certifiedHigh0_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 221
  · exact certifiedHigh0_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 238
  · exact certifiedHigh0_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  by_cases t4 : b < 251
  · exact certifiedHigh0_4 b hb (by omega) t4 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
