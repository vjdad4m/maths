import CardinalityTwelveSevenTiedFourSeparateOrbit0Part0
import CardinalityTwelveSevenTiedFourSeparateOrbit0Part1
import CardinalityTwelveSevenTiedFourSeparateOrbit0Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFourSeparateOrbitOK0 : ∀ b∈cardinalityTwelveSevenTiedFourSeparateWires0, orbitChoiceValid cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedFourSeparateWires0_0 ++ cardinalityTwelveSevenTiedFourSeparateWires0_1 ++ cardinalityTwelveSevenTiedFourSeparateWires0_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFourSeparateOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFourSeparateOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSevenTiedFourSeparateOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
