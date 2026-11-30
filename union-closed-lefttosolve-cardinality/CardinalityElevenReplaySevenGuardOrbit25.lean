import CardinalityElevenReplaySevenGuardOrbit25Part0
import CardinalityElevenReplaySevenGuardOrbit25Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK25 : ∀ b∈cardinalityElevenReplaySevenGuardWires25, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix25 772 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires25_0 ++ cardinalityElevenReplaySevenGuardWires25_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK25Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK25Part0 b h

end UnionClosedBoundary.FiniteMask
