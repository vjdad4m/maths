import CardinalityTwelveEightTiedTriplePeripheralOrbit6Part0
import CardinalityTwelveEightTiedTriplePeripheralOrbit6Part1
import CardinalityTwelveEightTiedTriplePeripheralOrbit6Part2
import CardinalityTwelveEightTiedTriplePeripheralOrbit6Part3
import CardinalityTwelveEightTiedTriplePeripheralOrbit6Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedTriplePeripheralOrbitOK6 : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires6, orbitChoiceValid cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix6 25 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedTriplePeripheralWires6_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_3 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK6Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK6Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK6Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK6Part1 b
  intro h
  exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK6Part0 b h

end UnionClosedBoundary.FiniteMask
