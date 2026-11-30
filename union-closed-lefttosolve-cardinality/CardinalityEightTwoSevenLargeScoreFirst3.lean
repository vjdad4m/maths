import CardinalityEightTwoSevenLargeScoreFirst3Part0
import CardinalityEightTwoSevenLargeScoreFirst3Part1
import CardinalityEightTwoSevenLargeScoreFirst3Part2
import CardinalityEightTwoSevenLargeScoreFirst3Part3
import CardinalityEightTwoSevenLargeScoreFirst3Part4

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst3 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 119 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 119 b c d = true) : sourceOfScore [119,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 119 < x → 123 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 183
  · exact certifiedHigh3_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 215
  · exact certifiedHigh3_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 235
  · exact certifiedHigh3_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 246
  · exact certifiedHigh3_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  by_cases t4 : b < 251
  · exact certifiedHigh3_4 b hb (by omega) t4 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
