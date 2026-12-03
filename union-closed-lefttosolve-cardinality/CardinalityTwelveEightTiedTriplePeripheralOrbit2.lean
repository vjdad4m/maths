import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part0
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part1
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part2
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part3
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part4
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part5
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part6
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part7
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part8
import CardinalityTwelveEightTiedTriplePeripheralOrbit2Part9

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedTriplePeripheralOrbitOK2 : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires2, orbitChoiceValid cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix2 15 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedTriplePeripheralWires2_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_3 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_4 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_5 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_6 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_7 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_8 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_9) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part1 b
  intro h
  exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK2Part0 b h

end UnionClosedBoundary.FiniteMask
