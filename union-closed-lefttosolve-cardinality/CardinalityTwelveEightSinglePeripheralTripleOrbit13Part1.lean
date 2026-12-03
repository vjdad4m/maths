import CardinalityTwelveEightSinglePeripheralTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires13_1, orbitChoiceSorted cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix13 275 b := by
  decide +kernel

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK13Part1 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires13_1, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix13 275 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
