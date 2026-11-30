import CardinalityEightTwoSevenLargeScoreFirst10Part0
import CardinalityEightTwoSevenLargeScoreFirst10Part1
import CardinalityEightTwoSevenLargeScoreFirst10Part2

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst10 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 187 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 187 b c d = true) : sourceOfScore [187,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 187 < x → 189 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 221
  · exact certifiedHigh10_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 238
  · exact certifiedHigh10_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 251
  · exact certifiedHigh10_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
