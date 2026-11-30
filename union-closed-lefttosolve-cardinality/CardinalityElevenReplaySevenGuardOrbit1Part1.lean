import CardinalityElevenReplaySevenGuardData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySevenGuardWires1_1, orbitChoiceSorted cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix1 385 b := by
  decide +kernel

theorem cardinalityElevenReplaySevenGuardOrbitOK1Part1 : ∀ b∈cardinalityElevenReplaySevenGuardWires1_1, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix1 385 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
