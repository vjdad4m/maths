import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck13 : ∀ b∈List.range 64, fiveCubeCheck (832+b) := by decide +kernel
#print axioms fiveCubeCheck13
end UnionClosedBoundary.FiniteMask
