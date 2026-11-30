import CardinalityTwelveSevenTiedFourPlusData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedFourPlusWires0_4, orbitChoiceSorted cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusFix0 7 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedFourPlusOrbitOK0Part4 : ∀ b∈cardinalityTwelveSevenTiedFourPlusWires0_4, orbitChoiceValid cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
