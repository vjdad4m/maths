import CardinalityTwelveSevenTwoPairsPeripheralOrbit14Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit14Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit14Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK14 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires14, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix14 403 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires14_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires14_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires14_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK14Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK14Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK14Part0 b h

end UnionClosedBoundary.FiniteMask
