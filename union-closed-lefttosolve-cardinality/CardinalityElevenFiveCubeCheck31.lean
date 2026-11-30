import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck31 : ∀ b∈List.range 64, fiveCubeCheck (1984+b) := by decide +kernel
#print axioms fiveCubeCheck31
end UnionClosedBoundary.FiniteMask
