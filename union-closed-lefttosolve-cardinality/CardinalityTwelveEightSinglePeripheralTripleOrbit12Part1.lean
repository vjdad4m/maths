import CardinalityTwelveEightSinglePeripheralTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires12_1, orbitChoiceSorted cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix12 51 b := by
  decide +kernel

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK12Part1 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires12_1, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix12 51 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
