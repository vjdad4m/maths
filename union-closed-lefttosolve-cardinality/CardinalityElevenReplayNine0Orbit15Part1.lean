import CardinalityElevenReplayNine0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine0Wires15_1, orbitChoiceSorted cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix15 177 b := by
  decide +kernel

theorem cardinalityElevenReplayNine0OrbitOK15Part1 : ∀ b∈cardinalityElevenReplayNine0Wires15_1, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix15 177 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
