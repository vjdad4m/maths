import CardinalityTwelveSevenTwoPairsPeripheralOrbit0Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit0Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit0Part2
import CardinalityTwelveSevenTwoPairsPeripheralOrbit0Part3
import CardinalityTwelveSevenTwoPairsPeripheralOrbit0Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK0 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires0, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires0_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
