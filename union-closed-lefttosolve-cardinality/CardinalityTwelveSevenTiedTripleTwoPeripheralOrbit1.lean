import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit1Part0
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit1Part1
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit1Part2
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit1Part3
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit1Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1 : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires1, orbitChoiceValid cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix1 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_0 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_1 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_2 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_3 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
