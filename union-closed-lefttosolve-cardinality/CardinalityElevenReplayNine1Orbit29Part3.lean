import CardinalityElevenReplayNine1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine1Wires29_3, orbitChoiceSorted cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix29 521 b := by
  decide +kernel

theorem cardinalityElevenReplayNine1OrbitOK29Part3 : ∀ b∈cardinalityElevenReplayNine1Wires29_3, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix29 521 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
