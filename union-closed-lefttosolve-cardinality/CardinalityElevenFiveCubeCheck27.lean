import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck27 : ∀ b∈List.range 64, fiveCubeCheck (1728+b) := by decide +kernel
#print axioms fiveCubeCheck27
end UnionClosedBoundary.FiniteMask
