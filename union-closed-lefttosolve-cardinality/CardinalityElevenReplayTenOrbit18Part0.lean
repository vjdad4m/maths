import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires18_0, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix18 1537 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK18Part0 : ∀ b∈cardinalityElevenReplayTenWires18_0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix18 1537 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
