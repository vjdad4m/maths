import CardinalityTwelveEightSinglePeripheralTripleOrbit13Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit13Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit13Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK13 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires13, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix13 275 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires13_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires13_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires13_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK13Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK13Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK13Part0 b h

end UnionClosedBoundary.FiniteMask
