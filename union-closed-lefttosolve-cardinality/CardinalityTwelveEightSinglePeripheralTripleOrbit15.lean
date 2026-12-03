import CardinalityTwelveEightSinglePeripheralTripleOrbit15Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit15Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit15Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK15 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires15, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix15 403 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires15_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires15_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires15_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK15Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK15Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK15Part0 b h

end UnionClosedBoundary.FiniteMask
