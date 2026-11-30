import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck9 : ∀ b∈List.range 64, fiveCubeCheck (576+b) := by decide +kernel
#print axioms fiveCubeCheck9
end UnionClosedBoundary.FiniteMask
