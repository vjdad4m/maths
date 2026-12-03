import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0Part0
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0Part1
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0Part2
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0Part3
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0Part4
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0 : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires0, orbitChoiceValid cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix0 1027 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_0 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_1 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_2 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_3 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_4 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_5) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
