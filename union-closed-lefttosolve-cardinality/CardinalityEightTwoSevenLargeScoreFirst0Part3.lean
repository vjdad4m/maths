import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh0_3 :
    ∀ b ∈ sixMasks, 221 ≤ b → b < 238 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 63 b c d = true →
      sourceOfScore [63,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
