import CardinalityElevenReplayNine1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine1Wires4_13, orbitChoiceSorted cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix4 527 b := by
  decide +kernel

theorem cardinalityElevenReplayNine1OrbitOK4Part13 : ∀ b∈cardinalityElevenReplayNine1Wires4_13, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix4 527 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
