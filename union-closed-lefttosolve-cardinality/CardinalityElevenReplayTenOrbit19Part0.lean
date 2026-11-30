import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires19_0, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix19 1027 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK19Part0 : ∀ b∈cardinalityElevenReplayTenWires19_0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix19 1027 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
