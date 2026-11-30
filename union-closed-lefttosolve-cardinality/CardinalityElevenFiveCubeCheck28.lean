import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck28 : ∀ b∈List.range 64, fiveCubeCheck (1792+b) := by decide +kernel
#print axioms fiveCubeCheck28
end UnionClosedBoundary.FiniteMask
