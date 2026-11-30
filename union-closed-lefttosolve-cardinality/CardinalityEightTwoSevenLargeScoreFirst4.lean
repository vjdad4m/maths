import CardinalityEightTwoSevenLargeScoreFirst4Part0
import CardinalityEightTwoSevenLargeScoreFirst4Part1
import CardinalityEightTwoSevenLargeScoreFirst4Part2
import CardinalityEightTwoSevenLargeScoreFirst4Part3
import CardinalityEightTwoSevenLargeScoreFirst4Part4

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst4 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 123 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 123 b c d = true) : sourceOfScore [123,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 123 < x → 125 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 187
  · exact certifiedHigh4_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 219
  · exact certifiedHigh4_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 237
  · exact certifiedHigh4_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 249
  · exact certifiedHigh4_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  by_cases t4 : b < 251
  · exact certifiedHigh4_4 b hb (by omega) t4 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
