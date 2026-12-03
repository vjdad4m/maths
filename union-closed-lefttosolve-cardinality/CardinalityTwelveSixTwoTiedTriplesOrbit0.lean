import CardinalityTwelveSixTwoTiedTriplesOrbit0Part0
import CardinalityTwelveSixTwoTiedTriplesOrbit0Part1
import CardinalityTwelveSixTwoTiedTriplesOrbit0Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTwoTiedTriplesOrbitOK0 : ∀ b∈cardinalityTwelveSixTwoTiedTriplesWires0, orbitChoiceValid cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSixTwoTiedTriplesWires0_0 ++ cardinalityTwelveSixTwoTiedTriplesWires0_1 ++ cardinalityTwelveSixTwoTiedTriplesWires0_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSixTwoTiedTriplesOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSixTwoTiedTriplesOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSixTwoTiedTriplesOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
