import CardinalityElevenReplayNoTriplesOrbit1Part0
import CardinalityElevenReplayNoTriplesOrbit1Part1
import CardinalityElevenReplayNoTriplesOrbit1Part2
import CardinalityElevenReplayNoTriplesOrbit1Part3
import CardinalityElevenReplayNoTriplesOrbit1Part4
import CardinalityElevenReplayNoTriplesOrbit1Part5
import CardinalityElevenReplayNoTriplesOrbit1Part6
import CardinalityElevenReplayNoTriplesOrbit1Part7
import CardinalityElevenReplayNoTriplesOrbit1Part8
import CardinalityElevenReplayNoTriplesOrbit1Part9
import CardinalityElevenReplayNoTriplesOrbit1Part10
import CardinalityElevenReplayNoTriplesOrbit1Part11
import CardinalityElevenReplayNoTriplesOrbit1Part12
import CardinalityElevenReplayNoTriplesOrbit1Part13
import CardinalityElevenReplayNoTriplesOrbit1Part14
import CardinalityElevenReplayNoTriplesOrbit1Part15
import CardinalityElevenReplayNoTriplesOrbit1Part16
import CardinalityElevenReplayNoTriplesOrbit1Part17
import CardinalityElevenReplayNoTriplesOrbit1Part18
import CardinalityElevenReplayNoTriplesOrbit1Part19
import CardinalityElevenReplayNoTriplesOrbit1Part20
import CardinalityElevenReplayNoTriplesOrbit1Part21
import CardinalityElevenReplayNoTriplesOrbit1Part22
import CardinalityElevenReplayNoTriplesOrbit1Part23
import CardinalityElevenReplayNoTriplesOrbit1Part24
import CardinalityElevenReplayNoTriplesOrbit1Part25
import CardinalityElevenReplayNoTriplesOrbit1Part26
import CardinalityElevenReplayNoTriplesOrbit1Part27
import CardinalityElevenReplayNoTriplesOrbit1Part28
import CardinalityElevenReplayNoTriplesOrbit1Part29
import CardinalityElevenReplayNoTriplesOrbit1Part30
import CardinalityElevenReplayNoTriplesOrbit1Part31
import CardinalityElevenReplayNoTriplesOrbit1Part32
import CardinalityElevenReplayNoTriplesOrbit1Part33
import CardinalityElevenReplayNoTriplesOrbit1Part34
import CardinalityElevenReplayNoTriplesOrbit1Part35
import CardinalityElevenReplayNoTriplesOrbit1Part36
import CardinalityElevenReplayNoTriplesOrbit1Part37
import CardinalityElevenReplayNoTriplesOrbit1Part38
import CardinalityElevenReplayNoTriplesOrbit1Part39
import CardinalityElevenReplayNoTriplesOrbit1Part40
import CardinalityElevenReplayNoTriplesOrbit1Part41
import CardinalityElevenReplayNoTriplesOrbit1Part42
import CardinalityElevenReplayNoTriplesOrbit1Part43
import CardinalityElevenReplayNoTriplesOrbit1Part44
import CardinalityElevenReplayNoTriplesOrbit1Part45
import CardinalityElevenReplayNoTriplesOrbit1Part46
import CardinalityElevenReplayNoTriplesOrbit1Part47
import CardinalityElevenReplayNoTriplesOrbit1Part48
import CardinalityElevenReplayNoTriplesOrbit1Part49
import CardinalityElevenReplayNoTriplesOrbit1Part50
import CardinalityElevenReplayNoTriplesOrbit1Part51
import CardinalityElevenReplayNoTriplesOrbit1Part52
import CardinalityElevenReplayNoTriplesOrbit1Part53
import CardinalityElevenReplayNoTriplesOrbit1Part54
import CardinalityElevenReplayNoTriplesOrbit1Part55
import CardinalityElevenReplayNoTriplesOrbit1Part56
import CardinalityElevenReplayNoTriplesOrbit1Part57
import CardinalityElevenReplayNoTriplesOrbit1Part58
import CardinalityElevenReplayNoTriplesOrbit1Part59
import CardinalityElevenReplayNoTriplesOrbit1Part60
import CardinalityElevenReplayNoTriplesOrbit1Part61
import CardinalityElevenReplayNoTriplesOrbit1Part62
import CardinalityElevenReplayNoTriplesOrbit1Part63
import CardinalityElevenReplayNoTriplesOrbit1Part64
import CardinalityElevenReplayNoTriplesOrbit1Part65

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesOrbitOK1 : ∀ b∈cardinalityElevenReplayNoTriplesWires1, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix1 31 b := by
  intro b h
  change b ∈ (cardinalityElevenReplayNoTriplesWires1_0 ++ cardinalityElevenReplayNoTriplesWires1_1 ++ cardinalityElevenReplayNoTriplesWires1_2 ++ cardinalityElevenReplayNoTriplesWires1_3 ++ cardinalityElevenReplayNoTriplesWires1_4 ++ cardinalityElevenReplayNoTriplesWires1_5 ++ cardinalityElevenReplayNoTriplesWires1_6 ++ cardinalityElevenReplayNoTriplesWires1_7 ++ cardinalityElevenReplayNoTriplesWires1_8 ++ cardinalityElevenReplayNoTriplesWires1_9 ++ cardinalityElevenReplayNoTriplesWires1_10 ++ cardinalityElevenReplayNoTriplesWires1_11 ++ cardinalityElevenReplayNoTriplesWires1_12 ++ cardinalityElevenReplayNoTriplesWires1_13 ++ cardinalityElevenReplayNoTriplesWires1_14 ++ cardinalityElevenReplayNoTriplesWires1_15 ++ cardinalityElevenReplayNoTriplesWires1_16 ++ cardinalityElevenReplayNoTriplesWires1_17 ++ cardinalityElevenReplayNoTriplesWires1_18 ++ cardinalityElevenReplayNoTriplesWires1_19 ++ cardinalityElevenReplayNoTriplesWires1_20 ++ cardinalityElevenReplayNoTriplesWires1_21 ++ cardinalityElevenReplayNoTriplesWires1_22 ++ cardinalityElevenReplayNoTriplesWires1_23 ++ cardinalityElevenReplayNoTriplesWires1_24 ++ cardinalityElevenReplayNoTriplesWires1_25 ++ cardinalityElevenReplayNoTriplesWires1_26 ++ cardinalityElevenReplayNoTriplesWires1_27 ++ cardinalityElevenReplayNoTriplesWires1_28 ++ cardinalityElevenReplayNoTriplesWires1_29 ++ cardinalityElevenReplayNoTriplesWires1_30 ++ cardinalityElevenReplayNoTriplesWires1_31 ++ cardinalityElevenReplayNoTriplesWires1_32 ++ cardinalityElevenReplayNoTriplesWires1_33 ++ cardinalityElevenReplayNoTriplesWires1_34 ++ cardinalityElevenReplayNoTriplesWires1_35 ++ cardinalityElevenReplayNoTriplesWires1_36 ++ cardinalityElevenReplayNoTriplesWires1_37 ++ cardinalityElevenReplayNoTriplesWires1_38 ++ cardinalityElevenReplayNoTriplesWires1_39 ++ cardinalityElevenReplayNoTriplesWires1_40 ++ cardinalityElevenReplayNoTriplesWires1_41 ++ cardinalityElevenReplayNoTriplesWires1_42 ++ cardinalityElevenReplayNoTriplesWires1_43 ++ cardinalityElevenReplayNoTriplesWires1_44 ++ cardinalityElevenReplayNoTriplesWires1_45 ++ cardinalityElevenReplayNoTriplesWires1_46 ++ cardinalityElevenReplayNoTriplesWires1_47 ++ cardinalityElevenReplayNoTriplesWires1_48 ++ cardinalityElevenReplayNoTriplesWires1_49 ++ cardinalityElevenReplayNoTriplesWires1_50 ++ cardinalityElevenReplayNoTriplesWires1_51 ++ cardinalityElevenReplayNoTriplesWires1_52 ++ cardinalityElevenReplayNoTriplesWires1_53 ++ cardinalityElevenReplayNoTriplesWires1_54 ++ cardinalityElevenReplayNoTriplesWires1_55 ++ cardinalityElevenReplayNoTriplesWires1_56 ++ cardinalityElevenReplayNoTriplesWires1_57 ++ cardinalityElevenReplayNoTriplesWires1_58 ++ cardinalityElevenReplayNoTriplesWires1_59 ++ cardinalityElevenReplayNoTriplesWires1_60 ++ cardinalityElevenReplayNoTriplesWires1_61 ++ cardinalityElevenReplayNoTriplesWires1_62 ++ cardinalityElevenReplayNoTriplesWires1_63 ++ cardinalityElevenReplayNoTriplesWires1_64 ++ cardinalityElevenReplayNoTriplesWires1_65) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part65 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part64 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part63 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part62 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part61 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part60 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part59 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part58 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part57 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part56 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part55 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part54 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part53 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part52 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part51 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part50 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part49 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part48 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part47 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part46 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part45 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part44 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part43 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part42 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part41 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part40 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part39 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part38 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part37 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part36 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part35 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part34 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part33 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part32 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part31 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part30 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part29 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part28 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part27 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part26 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part25 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part24 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part23 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part22 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part21 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part20 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part19 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part18 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesOrbitOK1Part1 b
  intro h
  exact cardinalityElevenReplayNoTriplesOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
