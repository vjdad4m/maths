import CardinalityTwelveSevenTwoPairsPeripheralOrbit31Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit31Part1
import CardinalityTwelveSevenTwoPairsPeripheralOrbit31Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK31 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires31, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix31 27 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires31_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires31_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires31_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK31Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK31Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK31Part0 b h

end UnionClosedBoundary.FiniteMask
