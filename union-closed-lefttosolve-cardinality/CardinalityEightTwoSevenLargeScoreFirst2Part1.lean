import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem certifiedHigh2_1 :
    ∀ b ∈ sixMasks, 175 ≤ b → b < 207 → ∀ c ∈ sixMasks, b < c →
    ∀ d ∈ sixMasks, c < d → fourHighValid 111 b c d = true →
      sourceOfScore [111,b,c,d] := by decide +kernel
end UnionClosedBoundary.EightTwoSeven
