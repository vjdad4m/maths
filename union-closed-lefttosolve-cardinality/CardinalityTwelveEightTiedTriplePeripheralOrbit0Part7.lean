import CardinalityTwelveEightTiedTriplePeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires0_7, orbitChoiceSorted cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix0 7 b := by
  decide +kernel

theorem cardinalityTwelveEightTiedTriplePeripheralOrbitOK0Part7 : ∀ b∈cardinalityTwelveEightTiedTriplePeripheralWires0_7, orbitChoiceValid cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
