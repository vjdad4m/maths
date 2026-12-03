import CardinalityTwelveSevenTiedTripleTwoPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_3, orbitChoiceSorted cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix1 7 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1Part3 : ∀ b∈cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_3, orbitChoiceValid cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix1 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
