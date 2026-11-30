import CardinalityTwelveSevenTiedFourSeparateData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedFourSeparateWires0_2, orbitChoiceSorted cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateFix0 7 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedFourSeparateOrbitOK0Part2 : ∀ b∈cardinalityTwelveSevenTiedFourSeparateWires0_2, orbitChoiceValid cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
