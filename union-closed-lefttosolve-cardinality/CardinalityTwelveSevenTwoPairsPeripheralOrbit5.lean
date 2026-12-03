import CardinalityTwelveSevenTwoPairsPeripheralOrbit5Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit5Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit5Part2
import CardinalityTwelveSevenTwoPairsPeripheralOrbit5Part3
import CardinalityTwelveSevenTwoPairsPeripheralOrbit5Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK5 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires5, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix5 15 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires5_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK5Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK5Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK5Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK5Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK5Part0 b h

end UnionClosedBoundary.FiniteMask
