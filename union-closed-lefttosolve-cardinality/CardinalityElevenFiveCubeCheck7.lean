import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem fiveCubeCheck7 : ∀ b∈List.range 64, fiveCubeCheck (448+b) := by decide +kernel
#print axioms fiveCubeCheck7
end UnionClosedBoundary.FiniteMask
