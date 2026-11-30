import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck17 : ∀ b∈List.range 64, fiveCubeCheck (1088+b) := by decide +kernel
#print axioms fiveCubeCheck17
end UnionClosedBoundary.FiniteMask
