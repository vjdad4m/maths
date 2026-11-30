import CardinalityElevenReplaySevenGuardOrbit5Part0
import CardinalityElevenReplaySevenGuardOrbit5Part1
import CardinalityElevenReplaySevenGuardOrbit5Part2
import CardinalityElevenReplaySevenGuardOrbit5Part3
import CardinalityElevenReplaySevenGuardOrbit5Part4
import CardinalityElevenReplaySevenGuardOrbit5Part5
import CardinalityElevenReplaySevenGuardOrbit5Part6
import CardinalityElevenReplaySevenGuardOrbit5Part7
import CardinalityElevenReplaySevenGuardOrbit5Part8
import CardinalityElevenReplaySevenGuardOrbit5Part9
import CardinalityElevenReplaySevenGuardOrbit5Part10
import CardinalityElevenReplaySevenGuardOrbit5Part11

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK5 : ∀ b∈cardinalityElevenReplaySevenGuardWires5, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix5 135 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires5_0 ++ cardinalityElevenReplaySevenGuardWires5_1 ++ cardinalityElevenReplaySevenGuardWires5_2 ++ cardinalityElevenReplaySevenGuardWires5_3 ++ cardinalityElevenReplaySevenGuardWires5_4 ++ cardinalityElevenReplaySevenGuardWires5_5 ++ cardinalityElevenReplaySevenGuardWires5_6 ++ cardinalityElevenReplaySevenGuardWires5_7 ++ cardinalityElevenReplaySevenGuardWires5_8 ++ cardinalityElevenReplaySevenGuardWires5_9 ++ cardinalityElevenReplaySevenGuardWires5_10 ++ cardinalityElevenReplaySevenGuardWires5_11) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK5Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK5Part0 b h

end UnionClosedBoundary.FiniteMask
