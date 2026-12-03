import CardinalityTwelveEightSinglePeripheralTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires25_1, orbitChoiceSorted cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix25 265 b := by
  decide +kernel

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK25Part1 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires25_1, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix25 265 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
