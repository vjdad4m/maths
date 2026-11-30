import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck30 : ∀ b∈List.range 64, fiveCubeCheck (1920+b) := by decide +kernel
#print axioms fiveCubeCheck30
end UnionClosedBoundary.FiniteMask
