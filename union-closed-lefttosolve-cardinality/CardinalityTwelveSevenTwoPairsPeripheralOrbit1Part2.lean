import CardinalityTwelveSevenTwoPairsPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires1_2, orbitChoiceSorted cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix1 2051 b := by
  decide +kernel

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK1Part2 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires1_2, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix1 2051 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
