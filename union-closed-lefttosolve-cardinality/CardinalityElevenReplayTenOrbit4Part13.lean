import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires4_13, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix4 31 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK4Part13 : ∀ b∈cardinalityElevenReplayTenWires4_13, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix4 31 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
