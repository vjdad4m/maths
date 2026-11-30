import CardinalityElevenReplaySevenGuardData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySevenGuardWires3_0, orbitChoiceSorted cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix3 896 b := by
  decide +kernel

theorem cardinalityElevenReplaySevenGuardOrbitOK3Part0 : ∀ b∈cardinalityElevenReplaySevenGuardWires3_0, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix3 896 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
