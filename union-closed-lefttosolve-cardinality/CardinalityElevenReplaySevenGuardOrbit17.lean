import CardinalityElevenReplaySevenGuardOrbit17Part0
import CardinalityElevenReplaySevenGuardOrbit17Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK17 : ∀ b∈cardinalityElevenReplaySevenGuardWires17, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix17 14 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires17_0 ++ cardinalityElevenReplaySevenGuardWires17_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK17Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK17Part0 b h

end UnionClosedBoundary.FiniteMask
