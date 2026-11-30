import CardinalityElevenReplaySevenGuardData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySevenGuardWires5_7, orbitChoiceSorted cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix5 135 b := by
  decide +kernel

theorem cardinalityElevenReplaySevenGuardOrbitOK5Part7 : ∀ b∈cardinalityElevenReplaySevenGuardWires5_7, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix5 135 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
