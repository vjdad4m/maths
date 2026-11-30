import CardinalityTwelveSevenTiedFiveData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedFiveWires0_4, orbitChoiceSorted cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveFix0 7 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedFiveOrbitOK0Part4 : ∀ b∈cardinalityTwelveSevenTiedFiveWires0_4, orbitChoiceValid cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
