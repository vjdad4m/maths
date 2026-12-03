import CardinalityTwelveEightSinglePeripheralTripleOrbit12Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit12Part1
import CardinalityTwelveEightSinglePeripheralTripleOrbit12Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK12 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires12, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix12 51 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires12_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires12_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires12_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK12Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK12Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK12Part0 b h

end UnionClosedBoundary.FiniteMask
