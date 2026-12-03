import CardinalityTwelveSevenTwoPairsPeripheralOrbit1Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit1Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit1Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK1 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires1, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix1 2051 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires1_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires1_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires1_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
