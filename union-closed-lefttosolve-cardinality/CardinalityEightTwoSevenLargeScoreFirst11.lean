import CardinalityEightTwoSevenLargeScoreFirst11Part0
import CardinalityEightTwoSevenLargeScoreFirst11Part1
import CardinalityEightTwoSevenLargeScoreFirst11Part2

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst11 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 189 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 189 b c d = true) : sourceOfScore [189,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 189 < x → 190 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 222
  · exact certifiedHigh11_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 243
  · exact certifiedHigh11_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 251
  · exact certifiedHigh11_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
