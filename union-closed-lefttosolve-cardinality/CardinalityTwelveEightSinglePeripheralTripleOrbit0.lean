import CardinalityTwelveEightSinglePeripheralTripleOrbit0Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit0Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit0Part2
import CardinalityTwelveEightSinglePeripheralTripleOrbit0Part3
import CardinalityTwelveEightSinglePeripheralTripleOrbit0Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK0 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires0, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires0_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
