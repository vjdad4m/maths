import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part0
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part1
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part2
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part3
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part4
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part5
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part6
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part7
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part8
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3Part9

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3 : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires3, orbitChoiceValid cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix3 1031 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_0 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_1 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_2 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_3 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_4 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_5 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_6 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_7 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_8 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_9) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part1 b
  intro h
  exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3Part0 b h

end UnionClosedBoundary.FiniteMask
