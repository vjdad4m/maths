import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck14 : ∀ b∈List.range 64, fiveCubeCheck (896+b) := by decide +kernel
#print axioms fiveCubeCheck14
end UnionClosedBoundary.FiniteMask
