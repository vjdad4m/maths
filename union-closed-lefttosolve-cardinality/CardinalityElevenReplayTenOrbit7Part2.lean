import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires7_2, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix7 51 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK7Part2 : ∀ b∈cardinalityElevenReplayTenWires7_2, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix7 51 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
