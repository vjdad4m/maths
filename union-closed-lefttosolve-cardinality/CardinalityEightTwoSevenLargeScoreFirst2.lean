import CardinalityEightTwoSevenLargeScoreFirst2Part0
import CardinalityEightTwoSevenLargeScoreFirst2Part1
import CardinalityEightTwoSevenLargeScoreFirst2Part2
import CardinalityEightTwoSevenLargeScoreFirst2Part3
import CardinalityEightTwoSevenLargeScoreFirst2Part4

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst2 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 111 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 111 b c d = true) : sourceOfScore [111,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 111 < x → 119 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 175
  · exact certifiedHigh2_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 207
  · exact certifiedHigh2_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 231
  · exact certifiedHigh2_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 245
  · exact certifiedHigh2_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  by_cases t4 : b < 251
  · exact certifiedHigh2_4 b hb (by omega) t4 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
