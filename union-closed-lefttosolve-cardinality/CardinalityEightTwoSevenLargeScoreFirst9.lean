import CardinalityEightTwoSevenLargeScoreFirst9Part0
import CardinalityEightTwoSevenLargeScoreFirst9Part1
import CardinalityEightTwoSevenLargeScoreFirst9Part2
import CardinalityEightTwoSevenLargeScoreFirst9Part3

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst9 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 183 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 183 b c d = true) : sourceOfScore [183,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 183 < x → 187 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 219
  · exact certifiedHigh9_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 237
  · exact certifiedHigh9_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 249
  · exact certifiedHigh9_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 251
  · exact certifiedHigh9_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
