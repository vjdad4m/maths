import CardinalityTwelveEightSinglePeripheralTripleOrbit25Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit25Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK25 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires25, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix25 265 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires25_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires25_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK25Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK25Part0 b h

end UnionClosedBoundary.FiniteMask
