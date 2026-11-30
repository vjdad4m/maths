import CardinalityElevenReplaySevenGuardOrbit8Part0
import CardinalityElevenReplaySevenGuardOrbit8Part1
import CardinalityElevenReplaySevenGuardOrbit8Part2
import CardinalityElevenReplaySevenGuardOrbit8Part3
import CardinalityElevenReplaySevenGuardOrbit8Part4
import CardinalityElevenReplaySevenGuardOrbit8Part5
import CardinalityElevenReplaySevenGuardOrbit8Part6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK8 : ∀ b∈cardinalityElevenReplaySevenGuardWires8, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix8 653 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires8_0 ++ cardinalityElevenReplaySevenGuardWires8_1 ++ cardinalityElevenReplaySevenGuardWires8_2 ++ cardinalityElevenReplaySevenGuardWires8_3 ++ cardinalityElevenReplaySevenGuardWires8_4 ++ cardinalityElevenReplaySevenGuardWires8_5 ++ cardinalityElevenReplaySevenGuardWires8_6) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK8Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK8Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK8Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK8Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK8Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK8Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK8Part0 b h

end UnionClosedBoundary.FiniteMask
