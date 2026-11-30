import CardinalityElevenReplayNine0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine0Wires3_12, orbitChoiceSorted cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix3 31 b := by
  decide +kernel

theorem cardinalityElevenReplayNine0OrbitOK3Part12 : ∀ b∈cardinalityElevenReplayNine0Wires3_12, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix3 31 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
