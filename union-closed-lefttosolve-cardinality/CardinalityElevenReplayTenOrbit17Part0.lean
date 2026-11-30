import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires17_0, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix17 1544 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK17Part0 : ∀ b∈cardinalityElevenReplayTenWires17_0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix17 1544 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
