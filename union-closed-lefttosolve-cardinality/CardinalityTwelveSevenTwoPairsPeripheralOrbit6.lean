import CardinalityTwelveSevenTwoPairsPeripheralOrbit6Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit6Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit6Part2
import CardinalityTwelveSevenTwoPairsPeripheralOrbit6Part3
import CardinalityTwelveSevenTwoPairsPeripheralOrbit6Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK6 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires6, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix6 2055 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires6_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK6Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK6Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK6Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK6Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK6Part0 b h

end UnionClosedBoundary.FiniteMask
