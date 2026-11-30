import CardinalityElevenReplayTenData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayTenWires3_16, orbitChoiceSorted cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix3 15 b := by
  decide +kernel

theorem cardinalityElevenReplayTenOrbitOK3Part16 : ∀ b∈cardinalityElevenReplayTenWires3_16, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix3 15 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
