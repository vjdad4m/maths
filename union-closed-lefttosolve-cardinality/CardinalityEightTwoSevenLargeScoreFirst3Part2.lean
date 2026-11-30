import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh3_2 :
    ∀ b ∈ sixMasks, 215 ≤ b → b < 235 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 119 b c d = true →
      sourceOfScore [119,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
