import CardinalityElevenReplayNine0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine0Wires32_3, orbitChoiceSorted cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix32 27 b := by
  decide +kernel

theorem cardinalityElevenReplayNine0OrbitOK32Part3 : ∀ b∈cardinalityElevenReplayNine0Wires32_3, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix32 27 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
