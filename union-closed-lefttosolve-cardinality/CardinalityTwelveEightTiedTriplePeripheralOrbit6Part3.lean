import CardinalityTwelveEightTiedTriplePeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires6_3, orbitChoiceSorted cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix6 25 b := by
  decide +kernel

theorem cardinalityTwelveEightTiedTriplePeripheralOrbitOK6Part3 : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires6_3, orbitChoiceValid cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix6 25 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
