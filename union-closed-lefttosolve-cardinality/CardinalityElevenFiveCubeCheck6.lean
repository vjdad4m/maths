import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck6 : ∀ b∈List.range 64, fiveCubeCheck (384+b) := by decide +kernel
#print axioms fiveCubeCheck6
end UnionClosedBoundary.FiniteMask
