import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck23 : ∀ b∈List.range 64, fiveCubeCheck (1472+b) := by decide +kernel
#print axioms fiveCubeCheck23
end UnionClosedBoundary.FiniteMask
