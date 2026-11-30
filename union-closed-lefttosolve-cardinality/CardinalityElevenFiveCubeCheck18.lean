import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck18 : ∀ b∈List.range 64, fiveCubeCheck (1152+b) := by decide +kernel
#print axioms fiveCubeCheck18
end UnionClosedBoundary.FiniteMask
