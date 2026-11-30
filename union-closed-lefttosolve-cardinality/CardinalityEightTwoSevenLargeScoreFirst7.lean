import CardinalityEightTwoSevenLargeScoreFirst7Part0
import CardinalityEightTwoSevenLargeScoreFirst7Part1
import CardinalityEightTwoSevenLargeScoreFirst7Part2
import CardinalityEightTwoSevenLargeScoreFirst7Part3

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst7 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 159 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 159 b c d = true) : sourceOfScore [159,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 159 < x → 175 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 207
  · exact certifiedHigh7_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 231
  · exact certifiedHigh7_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 245
  · exact certifiedHigh7_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 251
  · exact certifiedHigh7_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
