import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh11_0 :
    ∀ b ∈ sixMasks, 190 ≤ b → b < 222 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 189 b c d = true →
      sourceOfScore [189,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
