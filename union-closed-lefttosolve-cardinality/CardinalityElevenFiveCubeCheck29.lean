import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck29 : ∀ b∈List.range 64, fiveCubeCheck (1856+b) := by decide +kernel
#print axioms fiveCubeCheck29
end UnionClosedBoundary.FiniteMask
