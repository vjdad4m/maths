import CardinalityTwelveSevenTwoPairsPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires27_0, orbitChoiceSorted cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix27 392 b := by
  decide +kernel

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK27Part0 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires27_0, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix27 392 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
