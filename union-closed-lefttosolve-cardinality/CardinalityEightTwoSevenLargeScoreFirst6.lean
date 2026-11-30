import CardinalityEightTwoSevenLargeScoreFirst6Part0
import CardinalityEightTwoSevenLargeScoreFirst6Part1
import CardinalityEightTwoSevenLargeScoreFirst6Part2
import CardinalityEightTwoSevenLargeScoreFirst6Part3

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFirst6 (b c d : ℕ) (hb : b ∈ sixMasks) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks)
    (ha : 126 < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid 126 b c d = true) : sourceOfScore [126,b,c,d] := by
  have floor : ∀ x ∈ sixMasks, 126 < x → 159 ≤ x := by decide +kernel
  have l := floor b hb ha
  by_cases t0 : b < 190
  · exact certifiedHigh6_0 b hb (by omega) t0 c hc hbc d hd hcd hg
  by_cases t1 : b < 222
  · exact certifiedHigh6_1 b hb (by omega) t1 c hc hbc d hd hcd hg
  by_cases t2 : b < 243
  · exact certifiedHigh6_2 b hb (by omega) t2 c hc hbc d hd hcd hg
  by_cases t3 : b < 251
  · exact certifiedHigh6_3 b hb (by omega) t3 c hc hbc d hd hcd hg
  have big : ∀ x ∈ sixMasks, x ≤ 252 := by decide +kernel
  have cc := big c hc
  have dd := big d hd
  omega

end UnionClosedBoundary.EightTwoSeven
