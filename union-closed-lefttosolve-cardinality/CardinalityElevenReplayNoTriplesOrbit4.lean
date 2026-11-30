import CardinalityElevenReplayNoTriplesOrbit4Part0
import CardinalityElevenReplayNoTriplesOrbit4Part1
import CardinalityElevenReplayNoTriplesOrbit4Part2
import CardinalityElevenReplayNoTriplesOrbit4Part3
import CardinalityElevenReplayNoTriplesOrbit4Part4
import CardinalityElevenReplayNoTriplesOrbit4Part5
import CardinalityElevenReplayNoTriplesOrbit4Part6
import CardinalityElevenReplayNoTriplesOrbit4Part7
import CardinalityElevenReplayNoTriplesOrbit4Part8
import CardinalityElevenReplayNoTriplesOrbit4Part9
import CardinalityElevenReplayNoTriplesOrbit4Part10
import CardinalityElevenReplayNoTriplesOrbit4Part11
import CardinalityElevenReplayNoTriplesOrbit4Part12
import CardinalityElevenReplayNoTriplesOrbit4Part13
import CardinalityElevenReplayNoTriplesOrbit4Part14
import CardinalityElevenReplayNoTriplesOrbit4Part15
import CardinalityElevenReplayNoTriplesOrbit4Part16
import CardinalityElevenReplayNoTriplesOrbit4Part17
import CardinalityElevenReplayNoTriplesOrbit4Part18
import CardinalityElevenReplayNoTriplesOrbit4Part19

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesOrbitOK4 : ∀ b∈cardinalityElevenReplayNoTriplesWires4, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix4 113 b := by
  intro b h
  change b ∈ (cardinalityElevenReplayNoTriplesWires4_0 ++ cardinalityElevenReplayNoTriplesWires4_1 ++ cardinalityElevenReplayNoTriplesWires4_2 ++ cardinalityElevenReplayNoTriplesWires4_3 ++ cardinalityElevenReplayNoTriplesWires4_4 ++ cardinalityElevenReplayNoTriplesWires4_5 ++ cardinalityElevenReplayNoTriplesWires4_6 ++ cardinalityElevenReplayNoTriplesWires4_7 ++ cardinalityElevenReplayNoTriplesWires4_8 ++ cardinalityElevenReplayNoTriplesWires4_9 ++ cardinalityElevenReplayNoTriplesWires4_10 ++ cardinalityElevenReplayNoTriplesWires4_11 ++ cardinalityElevenReplayNoTriplesWires4_12 ++ cardinalityElevenReplayNoTriplesWires4_13 ++ cardinalityElevenReplayNoTriplesWires4_14 ++ cardinalityElevenReplayNoTriplesWires4_15 ++ cardinalityElevenReplayNoTriplesWires4_16 ++ cardinalityElevenReplayNoTriplesWires4_17 ++ cardinalityElevenReplayNoTriplesWires4_18 ++ cardinalityElevenReplayNoTriplesWires4_19) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part19 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part18 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK4Part1 b
  intro h
  exact cardinalityElevenReplayNoTriplesOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
