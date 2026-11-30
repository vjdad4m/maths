import CardinalityTwelveEightTiedFourData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightTiedFourWires1_4, orbitChoiceSorted cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix1 15 b := by
  decide +kernel

theorem cardinalityTwelveEightTiedFourOrbitOK1Part4 : ∀ b∈cardinalityTwelveEightTiedFourWires1_4, orbitChoiceValid cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix1 15 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
