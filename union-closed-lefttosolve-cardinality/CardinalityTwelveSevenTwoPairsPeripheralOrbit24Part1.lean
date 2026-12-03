import CardinalityTwelveSevenTwoPairsPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires24_1, orbitChoiceSorted cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix24 2057 b := by
  decide +kernel

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK24Part1 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires24_1, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix24 2057 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
