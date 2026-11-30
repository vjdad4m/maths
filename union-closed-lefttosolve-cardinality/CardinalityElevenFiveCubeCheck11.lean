import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck11 : ∀ b∈List.range 64, fiveCubeCheck (704+b) := by decide +kernel
#print axioms fiveCubeCheck11
end UnionClosedBoundary.FiniteMask
