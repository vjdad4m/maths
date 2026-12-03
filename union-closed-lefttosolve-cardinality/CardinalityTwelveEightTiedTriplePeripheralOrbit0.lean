import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part0
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part1
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part2
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part3
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part4
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part5
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part6
import CardinalityTwelveEightTiedTriplePeripheralOrbit0Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedTriplePeripheralOrbitOK0 : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires0, orbitChoiceValid cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedTriplePeripheralWires0_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_3 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_4 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_5 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_6 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_7) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
