import CardinalityTwelveSevenTwoPairsPeripheralOrbit8Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit8Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit8Part2
import CardinalityTwelveSevenTwoPairsPeripheralOrbit8Part3
import CardinalityTwelveSevenTwoPairsPeripheralOrbit8Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK8 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires8, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix8 399 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires8_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK8Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK8Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK8Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK8Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK8Part0 b h

end UnionClosedBoundary.FiniteMask
