import CardinalityTwelveEightSinglePeripheralTripleOrbit24Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit24Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit24Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK24 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires24, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix24 25 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires24_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires24_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires24_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK24Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK24Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK24Part0 b h

end UnionClosedBoundary.FiniteMask
