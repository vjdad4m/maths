import CardinalityTwelveSevenTwoPairsPeripheralOrbit13Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit13Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit13Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK13 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires13, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix13 51 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires13_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires13_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires13_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK13Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK13Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK13Part0 b h

end UnionClosedBoundary.FiniteMask
