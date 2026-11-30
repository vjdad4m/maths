import CardinalityElevenReplaySevenGuardData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySevenGuardWires4_12, orbitChoiceSorted cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix4 387 b := by
  decide +kernel

theorem cardinalityElevenReplaySevenGuardOrbitOK4Part12 : ∀ b∈cardinalityElevenReplaySevenGuardWires4_12, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix4 387 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
