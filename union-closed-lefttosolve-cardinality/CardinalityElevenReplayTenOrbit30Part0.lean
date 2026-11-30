import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires30_0, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix30 1033 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK30Part0 : ∀ b∈cardinalityElevenReplayTenWires30_0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix30 1033 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
