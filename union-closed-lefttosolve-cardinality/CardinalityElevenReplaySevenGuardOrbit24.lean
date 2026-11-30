import CardinalityElevenReplaySevenGuardOrbit24Part0
import CardinalityElevenReplaySevenGuardOrbit24Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK24 : ∀ b∈cardinalityElevenReplaySevenGuardWires24, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix24 13 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires24_0 ++ cardinalityElevenReplaySevenGuardWires24_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK24Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK24Part0 b h

end UnionClosedBoundary.FiniteMask
