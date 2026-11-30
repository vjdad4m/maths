import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck2 : ∀ b∈List.range 64, fiveCubeCheck (128+b) := by decide +kernel
#print axioms fiveCubeCheck2
end UnionClosedBoundary.FiniteMask
