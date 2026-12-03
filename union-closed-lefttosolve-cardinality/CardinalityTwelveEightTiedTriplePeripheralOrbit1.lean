import CardinalityTwelveEightTiedTriplePeripheralOrbit1Part0
import CardinalityTwelveEightTiedTriplePeripheralOrbit1Part1
import CardinalityTwelveEightTiedTriplePeripheralOrbit1Part2
import CardinalityTwelveEightTiedTriplePeripheralOrbit1Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedTriplePeripheralOrbitOK1 : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires1, orbitChoiceValid cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix1 2051 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedTriplePeripheralWires1_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires1_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires1_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires1_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK1Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveEightTiedTriplePeripheralOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
