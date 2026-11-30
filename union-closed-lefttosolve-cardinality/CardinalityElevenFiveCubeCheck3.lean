import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck3 : ∀ b∈List.range 64, fiveCubeCheck (192+b) := by decide +kernel
#print axioms fiveCubeCheck3
end UnionClosedBoundary.FiniteMask
