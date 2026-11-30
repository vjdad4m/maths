import CardinalityElevenReplaySevenGuardOrbit0Part0
import CardinalityElevenReplaySevenGuardOrbit0Part1
import CardinalityElevenReplaySevenGuardOrbit0Part2
import CardinalityElevenReplaySevenGuardOrbit0Part3
import CardinalityElevenReplaySevenGuardOrbit0Part4
import CardinalityElevenReplaySevenGuardOrbit0Part5
import CardinalityElevenReplaySevenGuardOrbit0Part6
import CardinalityElevenReplaySevenGuardOrbit0Part7
import CardinalityElevenReplaySevenGuardOrbit0Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK0 : ∀ b∈cardinalityElevenReplaySevenGuardWires0, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix0 131 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires0_0 ++ cardinalityElevenReplaySevenGuardWires0_1 ++ cardinalityElevenReplaySevenGuardWires0_2 ++ cardinalityElevenReplaySevenGuardWires0_3 ++ cardinalityElevenReplaySevenGuardWires0_4 ++ cardinalityElevenReplaySevenGuardWires0_5 ++ cardinalityElevenReplaySevenGuardWires0_6 ++ cardinalityElevenReplaySevenGuardWires0_7 ++ cardinalityElevenReplaySevenGuardWires0_8) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK0Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
