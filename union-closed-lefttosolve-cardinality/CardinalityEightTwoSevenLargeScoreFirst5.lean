import CardinalityEightTwoSevenLargeScoreFirst5Part0
import CardinalityEightTwoSevenLargeScoreFirst5Part1
import CardinalityEightTwoSevenLargeScoreFirst5Part2
import CardinalityEightTwoSevenLargeScoreFirst5Part3

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst5 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 125 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 125 b c d = true) : sourceOfScore [125,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 125 < x → 126 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 189
  · exact certifiedHigh5_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 221
  · exact certifiedHigh5_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 238
  · exact certifiedHigh5_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 251
  · exact certifiedHigh5_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
