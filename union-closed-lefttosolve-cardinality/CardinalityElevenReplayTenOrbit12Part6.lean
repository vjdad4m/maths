import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires12_6, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix12 25 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK12Part6 : ∀ b∈cardinalityElevenReplayTenWires12_6, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix12 25 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
