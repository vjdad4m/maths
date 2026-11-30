import CardinalityEightTwoSevenLargeScoreFirst1Part0
import CardinalityEightTwoSevenLargeScoreFirst1Part1
import CardinalityEightTwoSevenLargeScoreFirst1Part2
import CardinalityEightTwoSevenLargeScoreFirst1Part3
import CardinalityEightTwoSevenLargeScoreFirst1Part4

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst1 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 95 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 95 b c d = true) : sourceOfScore [95,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 95 < x → 111 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 159
  · exact certifiedHigh1_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 190
  · exact certifiedHigh1_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 222
  · exact certifiedHigh1_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 243
  · exact certifiedHigh1_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  by_cases t4 : b < 251
  · exact certifiedHigh1_4 b hb (by omega) t4 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
