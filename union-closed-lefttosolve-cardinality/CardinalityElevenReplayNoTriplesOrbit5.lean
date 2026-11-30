import CardinalityElevenReplayNoTriplesOrbit5Part0
import CardinalityElevenReplayNoTriplesOrbit5Part1
import CardinalityElevenReplayNoTriplesOrbit5Part2
import CardinalityElevenReplayNoTriplesOrbit5Part3
import CardinalityElevenReplayNoTriplesOrbit5Part4
import CardinalityElevenReplayNoTriplesOrbit5Part5
import CardinalityElevenReplayNoTriplesOrbit5Part6
import CardinalityElevenReplayNoTriplesOrbit5Part7
import CardinalityElevenReplayNoTriplesOrbit5Part8
import CardinalityElevenReplayNoTriplesOrbit5Part9
import CardinalityElevenReplayNoTriplesOrbit5Part10
import CardinalityElevenReplayNoTriplesOrbit5Part11
import CardinalityElevenReplayNoTriplesOrbit5Part12
import CardinalityElevenReplayNoTriplesOrbit5Part13
import CardinalityElevenReplayNoTriplesOrbit5Part14
import CardinalityElevenReplayNoTriplesOrbit5Part15
import CardinalityElevenReplayNoTriplesOrbit5Part16
import CardinalityElevenReplayNoTriplesOrbit5Part17
import CardinalityElevenReplayNoTriplesOrbit5Part18
import CardinalityElevenReplayNoTriplesOrbit5Part19
import CardinalityElevenReplayNoTriplesOrbit5Part20
import CardinalityElevenReplayNoTriplesOrbit5Part21
import CardinalityElevenReplayNoTriplesOrbit5Part22
import CardinalityElevenReplayNoTriplesOrbit5Part23
import CardinalityElevenReplayNoTriplesOrbit5Part24
import CardinalityElevenReplayNoTriplesOrbit5Part25
import CardinalityElevenReplayNoTriplesOrbit5Part26
import CardinalityElevenReplayNoTriplesOrbit5Part27
import CardinalityElevenReplayNoTriplesOrbit5Part28
import CardinalityElevenReplayNoTriplesOrbit5Part29

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesOrbitOK5 : ∀ b∈cardinalityElevenReplayNoTriplesWires5, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix5 115 b := by
  intro b h
  change b ∈ (cardinalityElevenReplayNoTriplesWires5_0 ++ cardinalityElevenReplayNoTriplesWires5_1 ++ cardinalityElevenReplayNoTriplesWires5_2 ++ cardinalityElevenReplayNoTriplesWires5_3 ++ cardinalityElevenReplayNoTriplesWires5_4 ++ cardinalityElevenReplayNoTriplesWires5_5 ++ cardinalityElevenReplayNoTriplesWires5_6 ++ cardinalityElevenReplayNoTriplesWires5_7 ++ cardinalityElevenReplayNoTriplesWires5_8 ++ cardinalityElevenReplayNoTriplesWires5_9 ++ cardinalityElevenReplayNoTriplesWires5_10 ++ cardinalityElevenReplayNoTriplesWires5_11 ++ cardinalityElevenReplayNoTriplesWires5_12 ++ cardinalityElevenReplayNoTriplesWires5_13 ++ cardinalityElevenReplayNoTriplesWires5_14 ++ cardinalityElevenReplayNoTriplesWires5_15 ++ cardinalityElevenReplayNoTriplesWires5_16 ++ cardinalityElevenReplayNoTriplesWires5_17 ++ cardinalityElevenReplayNoTriplesWires5_18 ++ cardinalityElevenReplayNoTriplesWires5_19 ++ cardinalityElevenReplayNoTriplesWires5_20 ++ cardinalityElevenReplayNoTriplesWires5_21 ++ cardinalityElevenReplayNoTriplesWires5_22 ++ cardinalityElevenReplayNoTriplesWires5_23 ++ cardinalityElevenReplayNoTriplesWires5_24 ++ cardinalityElevenReplayNoTriplesWires5_25 ++ cardinalityElevenReplayNoTriplesWires5_26 ++ cardinalityElevenReplayNoTriplesWires5_27 ++ cardinalityElevenReplayNoTriplesWires5_28 ++ cardinalityElevenReplayNoTriplesWires5_29) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part29 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part28 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part27 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part26 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part25 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part24 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part23 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part22 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part21 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part20 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part19 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part18 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK5Part1 b
  intro h
  exact cardinalityElevenReplayNoTriplesOrbitOK5Part0 b h

end UnionClosedBoundary.FiniteMask
