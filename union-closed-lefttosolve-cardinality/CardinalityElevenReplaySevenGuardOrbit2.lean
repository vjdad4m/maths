import CardinalityElevenReplaySevenGuardOrbit2Part0
import CardinalityElevenReplaySevenGuardOrbit2Part1
import CardinalityElevenReplaySevenGuardOrbit2Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK2 : ∀ b∈cardinalityElevenReplaySevenGuardWires2, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix2 7 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires2_0 ++ cardinalityElevenReplaySevenGuardWires2_1 ++ cardinalityElevenReplaySevenGuardWires2_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK2Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK2Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK2Part0 b h

end UnionClosedBoundary.FiniteMask
