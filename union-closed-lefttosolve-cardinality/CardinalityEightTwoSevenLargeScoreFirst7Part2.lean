import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh7_2 :
    ∀ b ∈ sixMasks, 231 ≤ b → b < 245 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 159 b c d = true →
      sourceOfScore [159,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
