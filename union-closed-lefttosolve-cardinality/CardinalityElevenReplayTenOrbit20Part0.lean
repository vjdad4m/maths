import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires20_0, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix20 57 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK20Part0 : ∀ b∈cardinalityElevenReplayTenWires20_0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix20 57 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
