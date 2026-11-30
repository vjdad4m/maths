import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh8_0 :
    ∀ b ∈ sixMasks, 183 ≤ b → b < 215 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 175 b c d = true →
      sourceOfScore [175,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
