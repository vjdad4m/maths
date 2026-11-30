import CardinalityElevenReplayNoTriplesOrbit0Part0
import CardinalityElevenReplayNoTriplesOrbit0Part1
import CardinalityElevenReplayNoTriplesOrbit0Part2
import CardinalityElevenReplayNoTriplesOrbit0Part3
import CardinalityElevenReplayNoTriplesOrbit0Part4
import CardinalityElevenReplayNoTriplesOrbit0Part5
import CardinalityElevenReplayNoTriplesOrbit0Part6
import CardinalityElevenReplayNoTriplesOrbit0Part7
import CardinalityElevenReplayNoTriplesOrbit0Part8
import CardinalityElevenReplayNoTriplesOrbit0Part9
import CardinalityElevenReplayNoTriplesOrbit0Part10
import CardinalityElevenReplayNoTriplesOrbit0Part11
import CardinalityElevenReplayNoTriplesOrbit0Part12
import CardinalityElevenReplayNoTriplesOrbit0Part13
import CardinalityElevenReplayNoTriplesOrbit0Part14
import CardinalityElevenReplayNoTriplesOrbit0Part15
import CardinalityElevenReplayNoTriplesOrbit0Part16
import CardinalityElevenReplayNoTriplesOrbit0Part17
import CardinalityElevenReplayNoTriplesOrbit0Part18
import CardinalityElevenReplayNoTriplesOrbit0Part19
import CardinalityElevenReplayNoTriplesOrbit0Part20
import CardinalityElevenReplayNoTriplesOrbit0Part21
import CardinalityElevenReplayNoTriplesOrbit0Part22
import CardinalityElevenReplayNoTriplesOrbit0Part23
import CardinalityElevenReplayNoTriplesOrbit0Part24
import CardinalityElevenReplayNoTriplesOrbit0Part25
import CardinalityElevenReplayNoTriplesOrbit0Part26
import CardinalityElevenReplayNoTriplesOrbit0Part27
import CardinalityElevenReplayNoTriplesOrbit0Part28
import CardinalityElevenReplayNoTriplesOrbit0Part29
import CardinalityElevenReplayNoTriplesOrbit0Part30
import CardinalityElevenReplayNoTriplesOrbit0Part31
import CardinalityElevenReplayNoTriplesOrbit0Part32
import CardinalityElevenReplayNoTriplesOrbit0Part33
import CardinalityElevenReplayNoTriplesOrbit0Part34
import CardinalityElevenReplayNoTriplesOrbit0Part35
import CardinalityElevenReplayNoTriplesOrbit0Part36
import CardinalityElevenReplayNoTriplesOrbit0Part37
import CardinalityElevenReplayNoTriplesOrbit0Part38
import CardinalityElevenReplayNoTriplesOrbit0Part39
import CardinalityElevenReplayNoTriplesOrbit0Part40
import CardinalityElevenReplayNoTriplesOrbit0Part41
import CardinalityElevenReplayNoTriplesOrbit0Part42
import CardinalityElevenReplayNoTriplesOrbit0Part43
import CardinalityElevenReplayNoTriplesOrbit0Part44
import CardinalityElevenReplayNoTriplesOrbit0Part45
import CardinalityElevenReplayNoTriplesOrbit0Part46
import CardinalityElevenReplayNoTriplesOrbit0Part47

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesOrbitOK0 : ∀ b∈cardinalityElevenReplayNoTriplesWires0, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix0 15 b := by
  intro b h
  change b ∈ (cardinalityElevenReplayNoTriplesWires0_0 ++ cardinalityElevenReplayNoTriplesWires0_1 ++ cardinalityElevenReplayNoTriplesWires0_2 ++ cardinalityElevenReplayNoTriplesWires0_3 ++ cardinalityElevenReplayNoTriplesWires0_4 ++ cardinalityElevenReplayNoTriplesWires0_5 ++ cardinalityElevenReplayNoTriplesWires0_6 ++ cardinalityElevenReplayNoTriplesWires0_7 ++ cardinalityElevenReplayNoTriplesWires0_8 ++ cardinalityElevenReplayNoTriplesWires0_9 ++ cardinalityElevenReplayNoTriplesWires0_10 ++ cardinalityElevenReplayNoTriplesWires0_11 ++ cardinalityElevenReplayNoTriplesWires0_12 ++ cardinalityElevenReplayNoTriplesWires0_13 ++ cardinalityElevenReplayNoTriplesWires0_14 ++ cardinalityElevenReplayNoTriplesWires0_15 ++ cardinalityElevenReplayNoTriplesWires0_16 ++ cardinalityElevenReplayNoTriplesWires0_17 ++ cardinalityElevenReplayNoTriplesWires0_18 ++ cardinalityElevenReplayNoTriplesWires0_19 ++ cardinalityElevenReplayNoTriplesWires0_20 ++ cardinalityElevenReplayNoTriplesWires0_21 ++ cardinalityElevenReplayNoTriplesWires0_22 ++ cardinalityElevenReplayNoTriplesWires0_23 ++ cardinalityElevenReplayNoTriplesWires0_24 ++ cardinalityElevenReplayNoTriplesWires0_25 ++ cardinalityElevenReplayNoTriplesWires0_26 ++ cardinalityElevenReplayNoTriplesWires0_27 ++ cardinalityElevenReplayNoTriplesWires0_28 ++ cardinalityElevenReplayNoTriplesWires0_29 ++ cardinalityElevenReplayNoTriplesWires0_30 ++ cardinalityElevenReplayNoTriplesWires0_31 ++ cardinalityElevenReplayNoTriplesWires0_32 ++ cardinalityElevenReplayNoTriplesWires0_33 ++ cardinalityElevenReplayNoTriplesWires0_34 ++ cardinalityElevenReplayNoTriplesWires0_35 ++ cardinalityElevenReplayNoTriplesWires0_36 ++ cardinalityElevenReplayNoTriplesWires0_37 ++ cardinalityElevenReplayNoTriplesWires0_38 ++ cardinalityElevenReplayNoTriplesWires0_39 ++ cardinalityElevenReplayNoTriplesWires0_40 ++ cardinalityElevenReplayNoTriplesWires0_41 ++ cardinalityElevenReplayNoTriplesWires0_42 ++ cardinalityElevenReplayNoTriplesWires0_43 ++ cardinalityElevenReplayNoTriplesWires0_44 ++ cardinalityElevenReplayNoTriplesWires0_45 ++ cardinalityElevenReplayNoTriplesWires0_46 ++ cardinalityElevenReplayNoTriplesWires0_47) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part47 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part46 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part45 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part44 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part43 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part42 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part41 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part40 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part39 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part38 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part37 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part36 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part35 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part34 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part33 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part32 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part31 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part30 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part29 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part28 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part27 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part26 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part25 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part24 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part23 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part22 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part21 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part20 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part19 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part18 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK0Part1 b
  intro h
  exact cardinalityElevenReplayNoTriplesOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
