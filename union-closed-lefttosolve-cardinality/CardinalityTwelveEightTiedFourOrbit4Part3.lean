import CardinalityTwelveEightTiedFourData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveEightTiedFourWires4_3, orbitChoiceSorted cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix4 25 b := by
  decide +kernel

theorem cardinalityTwelveEightTiedFourOrbitOK4Part3 : ∀ b∈cardinalityTwelveEightTiedFourWires4_3, orbitChoiceValid cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix4 25 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
