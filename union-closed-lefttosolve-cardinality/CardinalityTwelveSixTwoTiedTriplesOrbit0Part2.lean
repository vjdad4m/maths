import CardinalityTwelveSixTwoTiedTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSixTwoTiedTriplesWires0_2, orbitChoiceSorted cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesFix0 7 b := by
  decide +kernel

theorem cardinalityTwelveSixTwoTiedTriplesOrbitOK0Part2 : ∀ b∈cardinalityTwelveSixTwoTiedTriplesWires0_2, orbitChoiceValid cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesFix0 7 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
