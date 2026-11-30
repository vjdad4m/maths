import CardinalityElevenReplaySevenGuardData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySevenGuardWires0_3, orbitChoiceSorted cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix0 131 b := by
  decide +kernel

theorem cardinalityElevenReplaySevenGuardOrbitOK0Part3 : ∀ b∈cardinalityElevenReplaySevenGuardWires0_3, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix0 131 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
