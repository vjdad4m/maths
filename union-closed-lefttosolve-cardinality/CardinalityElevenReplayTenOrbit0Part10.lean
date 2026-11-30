import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires0_10, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix0 7 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK0Part10 : ∀ b∈cardinalityElevenReplayTenWires0_10, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
