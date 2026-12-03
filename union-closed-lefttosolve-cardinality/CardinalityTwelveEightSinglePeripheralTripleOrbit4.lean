import CardinalityTwelveEightSinglePeripheralTripleOrbit4Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit4Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit4Part2
import CardinalityTwelveEightSinglePeripheralTripleOrbit4Part3
import CardinalityTwelveEightSinglePeripheralTripleOrbit4Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK4 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires4, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix4 15 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires4_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK4Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
