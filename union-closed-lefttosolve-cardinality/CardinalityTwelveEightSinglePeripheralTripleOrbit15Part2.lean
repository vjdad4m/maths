import CardinalityTwelveEightSinglePeripheralTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires15_2, orbitChoiceSorted cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix15 403 b := by
  decide +kernel

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK15Part2 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires15_2, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix15 403 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
