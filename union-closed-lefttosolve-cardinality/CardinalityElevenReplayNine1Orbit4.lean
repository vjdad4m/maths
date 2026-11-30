import CardinalityElevenReplayNine1Orbit4Part0
import CardinalityElevenReplayNine1Orbit4Part1
import CardinalityElevenReplayNine1Orbit4Part2
import CardinalityElevenReplayNine1Orbit4Part3
import CardinalityElevenReplayNine1Orbit4Part4
import CardinalityElevenReplayNine1Orbit4Part5
import CardinalityElevenReplayNine1Orbit4Part6
import CardinalityElevenReplayNine1Orbit4Part7
import CardinalityElevenReplayNine1Orbit4Part8
import CardinalityElevenReplayNine1Orbit4Part9
import CardinalityElevenReplayNine1Orbit4Part10
import CardinalityElevenReplayNine1Orbit4Part11
import CardinalityElevenReplayNine1Orbit4Part12
import CardinalityElevenReplayNine1Orbit4Part13
import CardinalityElevenReplayNine1Orbit4Part14
import CardinalityElevenReplayNine1Orbit4Part15
import CardinalityElevenReplayNine1Orbit4Part16
import CardinalityElevenReplayNine1Orbit4Part17
import CardinalityElevenReplayNine1Orbit4Part18
import CardinalityElevenReplayNine1Orbit4Part19

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK4 : ∀ b∈cardinalityElevenReplayNine1Wires4, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix4 527 b := by
  intro b h
  change b ∈ (cardinalityElevenReplayNine1Wires4_0 ++ cardinalityElevenReplayNine1Wires4_1 ++ cardinalityElevenReplayNine1Wires4_2 ++ cardinalityElevenReplayNine1Wires4_3 ++ cardinalityElevenReplayNine1Wires4_4 ++ cardinalityElevenReplayNine1Wires4_5 ++ cardinalityElevenReplayNine1Wires4_6 ++ cardinalityElevenReplayNine1Wires4_7 ++ cardinalityElevenReplayNine1Wires4_8 ++ cardinalityElevenReplayNine1Wires4_9 ++ cardinalityElevenReplayNine1Wires4_10 ++ cardinalityElevenReplayNine1Wires4_11 ++ cardinalityElevenReplayNine1Wires4_12 ++ cardinalityElevenReplayNine1Wires4_13 ++ cardinalityElevenReplayNine1Wires4_14 ++ cardinalityElevenReplayNine1Wires4_15 ++ cardinalityElevenReplayNine1Wires4_16 ++ cardinalityElevenReplayNine1Wires4_17 ++ cardinalityElevenReplayNine1Wires4_18 ++ cardinalityElevenReplayNine1Wires4_19) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part19 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part18 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNine1OrbitOK4Part1 b
  intro h
  exact cardinalityElevenReplayNine1OrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
