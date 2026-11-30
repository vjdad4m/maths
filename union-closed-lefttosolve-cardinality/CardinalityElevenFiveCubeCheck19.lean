import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck19 : ∀ b∈List.range 64, fiveCubeCheck (1216+b) := by decide +kernel
#print axioms fiveCubeCheck19
end UnionClosedBoundary.FiniteMask
