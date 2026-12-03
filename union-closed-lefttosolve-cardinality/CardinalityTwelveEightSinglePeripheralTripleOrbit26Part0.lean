import CardinalityTwelveEightSinglePeripheralTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires26_0, orbitChoiceSorted cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix26 11 b := by
  decide +kernel

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK26Part0 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires26_0, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix26 11 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
