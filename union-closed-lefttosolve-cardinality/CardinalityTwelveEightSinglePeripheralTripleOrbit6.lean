import CardinalityTwelveEightSinglePeripheralTripleOrbit6Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit6Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit6Part2
import CardinalityTwelveEightSinglePeripheralTripleOrbit6Part3
import CardinalityTwelveEightSinglePeripheralTripleOrbit6Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK6 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires6, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix6 271 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires6_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK6Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK6Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK6Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK6Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK6Part0 b h

end UnionClosedBoundary.FiniteMask
