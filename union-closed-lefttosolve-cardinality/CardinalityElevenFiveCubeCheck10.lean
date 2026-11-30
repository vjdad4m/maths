import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck10 : ∀ b∈List.range 64, fiveCubeCheck (640+b) := by decide +kernel
#print axioms fiveCubeCheck10
end UnionClosedBoundary.FiniteMask
