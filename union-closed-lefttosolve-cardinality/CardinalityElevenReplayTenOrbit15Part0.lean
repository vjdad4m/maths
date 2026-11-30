import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires15_0, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix15 11 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK15Part0 : ∀ b∈cardinalityElevenReplayTenWires15_0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix15 11 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
