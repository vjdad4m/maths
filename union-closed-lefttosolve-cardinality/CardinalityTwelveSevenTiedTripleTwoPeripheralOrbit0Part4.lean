import CardinalityTwelveSevenTiedTripleTwoPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_4, orbitChoiceSorted cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix0 1027 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0Part4 : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_4, orbitChoiceValid cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix0 1027 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
