import CardinalityTwelveSevenTwoPairsPeripheralOrbit7Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit7Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit7Part2
import CardinalityTwelveSevenTwoPairsPeripheralOrbit7Part3
import CardinalityTwelveSevenTwoPairsPeripheralOrbit7Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK7 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires7, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix7 391 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires7_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK7Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK7Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK7Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK7Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK7Part0 b h

end UnionClosedBoundary.FiniteMask
