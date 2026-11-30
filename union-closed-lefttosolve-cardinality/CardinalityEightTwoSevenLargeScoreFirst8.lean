import CardinalityEightTwoSevenLargeScoreFirst8Part0
import CardinalityEightTwoSevenLargeScoreFirst8Part1
import CardinalityEightTwoSevenLargeScoreFirst8Part2
import CardinalityEightTwoSevenLargeScoreFirst8Part3

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst8 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 175 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 175 b c d = true) : sourceOfScore [175,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 175 < x → 183 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 215
  · exact certifiedHigh8_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 235
  · exact certifiedHigh8_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 246
  · exact certifiedHigh8_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 251
  · exact certifiedHigh8_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
