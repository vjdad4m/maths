import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck16 : ∀ b∈List.range 64, fiveCubeCheck (1024+b) := by decide +kernel
#print axioms fiveCubeCheck16
end UnionClosedBoundary.FiniteMask
