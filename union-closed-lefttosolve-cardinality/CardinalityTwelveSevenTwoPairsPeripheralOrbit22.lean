import CardinalityTwelveSevenTwoPairsPeripheralOrbit22Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit22Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit22Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK22 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires22, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix22 25 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires22_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires22_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires22_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK22Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK22Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK22Part0 b h

end UnionClosedBoundary.FiniteMask
