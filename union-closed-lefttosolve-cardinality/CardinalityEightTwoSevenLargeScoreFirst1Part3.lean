import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh1_3 :
    ∀ b ∈ sixMasks, 222 ≤ b → b < 243 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 95 b c d = true →
      sourceOfScore [95,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
