import CardinalityTwelveEightSinglePeripheralTripleOrbit5Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit5Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit5Part2
import CardinalityTwelveEightSinglePeripheralTripleOrbit5Part3
import CardinalityTwelveEightSinglePeripheralTripleOrbit5Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK5 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires5, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix5 263 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires5_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK5Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK5Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK5Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK5Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK5Part0 b h

end UnionClosedBoundary.FiniteMask
