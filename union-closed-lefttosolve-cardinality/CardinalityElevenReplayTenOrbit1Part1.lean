import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires1_1, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix1 1027 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK1Part1 : ∀ b∈cardinalityElevenReplayTenWires1_1, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix1 1027 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
