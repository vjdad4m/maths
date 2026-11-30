import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck1 : ∀ b∈List.range 64, fiveCubeCheck (64+b) := by decide +kernel
#print axioms fiveCubeCheck1
end UnionClosedBoundary.FiniteMask
