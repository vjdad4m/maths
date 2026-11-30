import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck5 : ∀ b∈List.range 64, fiveCubeCheck (320+b) := by decide +kernel
#print axioms fiveCubeCheck5
end UnionClosedBoundary.FiniteMask
