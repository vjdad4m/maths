import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck26 : ∀ b∈List.range 64, fiveCubeCheck (1664+b) := by decide +kernel
#print axioms fiveCubeCheck26
end UnionClosedBoundary.FiniteMask
