import CardinalityTwelveEightSinglePeripheralTripleOrbit7Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit7Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit7Part2
import CardinalityTwelveEightSinglePeripheralTripleOrbit7Part3
import CardinalityTwelveEightSinglePeripheralTripleOrbit7Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK7 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires7, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix7 391 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires7_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK7Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK7Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK7Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK7Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK7Part0 b h

end UnionClosedBoundary.FiniteMask
