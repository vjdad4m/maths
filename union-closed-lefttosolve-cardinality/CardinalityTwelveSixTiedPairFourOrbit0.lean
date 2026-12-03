import CardinalityTwelveSixTiedPairFourOrbit0Part0
import CardinalityTwelveSixTiedPairFourOrbit0Part1
import CardinalityTwelveSixTiedPairFourOrbit0Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTiedPairFourOrbitOK0 : ∀ b∈cardinalityTwelveSixTiedPairFourWires0, orbitChoiceValid cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSixTiedPairFourWires0_0 ++ cardinalityTwelveSixTiedPairFourWires0_1 ++ cardinalityTwelveSixTiedPairFourWires0_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSixTiedPairFourOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSixTiedPairFourOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSixTiedPairFourOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
