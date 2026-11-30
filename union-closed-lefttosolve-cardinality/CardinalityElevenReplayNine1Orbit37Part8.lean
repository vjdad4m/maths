import CardinalityElevenReplayNine1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNine1Wires37_8, orbitChoiceSorted cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix37 537 b := by
  decide +kernel

theorem cardinalityElevenReplayNine1OrbitOK37Part8 : ∀ b∈cardinalityElevenReplayNine1Wires37_8, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix37 537 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
