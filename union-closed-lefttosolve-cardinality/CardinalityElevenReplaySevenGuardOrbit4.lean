import CardinalityElevenReplaySevenGuardOrbit4Part0
import CardinalityElevenReplaySevenGuardOrbit4Part1
import CardinalityElevenReplaySevenGuardOrbit4Part2
import CardinalityElevenReplaySevenGuardOrbit4Part3
import CardinalityElevenReplaySevenGuardOrbit4Part4
import CardinalityElevenReplaySevenGuardOrbit4Part5
import CardinalityElevenReplaySevenGuardOrbit4Part6
import CardinalityElevenReplaySevenGuardOrbit4Part7
import CardinalityElevenReplaySevenGuardOrbit4Part8
import CardinalityElevenReplaySevenGuardOrbit4Part9
import CardinalityElevenReplaySevenGuardOrbit4Part10
import CardinalityElevenReplaySevenGuardOrbit4Part11
import CardinalityElevenReplaySevenGuardOrbit4Part12

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK4 : ∀ b∈cardinalityElevenReplaySevenGuardWires4, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix4 387 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires4_0 ++ cardinalityElevenReplaySevenGuardWires4_1 ++ cardinalityElevenReplaySevenGuardWires4_2 ++ cardinalityElevenReplaySevenGuardWires4_3 ++ cardinalityElevenReplaySevenGuardWires4_4 ++ cardinalityElevenReplaySevenGuardWires4_5 ++ cardinalityElevenReplaySevenGuardWires4_6 ++ cardinalityElevenReplaySevenGuardWires4_7 ++ cardinalityElevenReplaySevenGuardWires4_8 ++ cardinalityElevenReplaySevenGuardWires4_9 ++ cardinalityElevenReplaySevenGuardWires4_10 ++ cardinalityElevenReplaySevenGuardWires4_11 ++ cardinalityElevenReplaySevenGuardWires4_12) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK4Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
