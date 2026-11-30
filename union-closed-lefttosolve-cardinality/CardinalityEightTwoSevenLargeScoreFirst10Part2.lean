import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh10_2 :
    ∀ b ∈ sixMasks, 238 ≤ b → b < 251 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 187 b c d = true →
      sourceOfScore [187,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
