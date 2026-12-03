import CardinalityTwelveEightSinglePeripheralTripleOrbit1Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit1Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit1Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK1 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires1, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix1 259 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires1_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires1_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires1_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
