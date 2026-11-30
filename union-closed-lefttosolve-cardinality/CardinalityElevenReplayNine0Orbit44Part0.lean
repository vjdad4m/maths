import CardinalityElevenReplayNine0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine0Wires44_0, orbitChoiceSorted cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix44 1544 b := by
  decide +kernel

theorem cardinalityElevenReplayNine0OrbitOK44Part0 : ∀ b∈cardinalityElevenReplayNine0Wires44_0, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix44 1544 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
