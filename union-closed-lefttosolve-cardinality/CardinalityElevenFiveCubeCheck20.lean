import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck20 : ∀ b∈List.range 64, fiveCubeCheck (1280+b) := by decide +kernel
#print axioms fiveCubeCheck20
end UnionClosedBoundary.FiniteMask
