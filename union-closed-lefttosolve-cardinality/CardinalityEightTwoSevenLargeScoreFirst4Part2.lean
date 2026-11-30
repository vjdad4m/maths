import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh4_2 :
    ∀ b ∈ sixMasks, 219 ≤ b → b < 237 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 123 b c d = true →
      sourceOfScore [123,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
