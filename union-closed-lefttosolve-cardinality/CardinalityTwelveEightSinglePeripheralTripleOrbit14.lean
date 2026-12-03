import CardinalityTwelveEightSinglePeripheralTripleOrbit14Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit14Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit14Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK14 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires14, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix14 307 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires14_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires14_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires14_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK14Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK14Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK14Part0 b h

end UnionClosedBoundary.FiniteMask
