import CardinalityTwelveSixTiedPairFourData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSixTiedPairFourWires0_1, orbitChoiceSorted cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourFix0 7 b := by
  decide +kernel

theorem cardinalityTwelveSixTiedPairFourOrbitOK0Part1 : ∀ b∈cardinalityTwelveSixTiedPairFourWires0_1, orbitChoiceValid cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
