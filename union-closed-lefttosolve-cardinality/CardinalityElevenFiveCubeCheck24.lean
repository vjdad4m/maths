import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck24 : ∀ b∈List.range 64, fiveCubeCheck (1536+b) := by decide +kernel
#print axioms fiveCubeCheck24
end UnionClosedBoundary.FiniteMask
