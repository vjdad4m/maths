import CardinalityTwelveEightTiedFourOrbit4Part0
import CardinalityTwelveEightTiedFourOrbit4Part1
import CardinalityTwelveEightTiedFourOrbit4Part2
import CardinalityTwelveEightTiedFourOrbit4Part3
import CardinalityTwelveEightTiedFourOrbit4Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedFourOrbitOK4 : ∀ b∈cardinalityTwelveEightTiedFourWires4, orbitChoiceValid cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix4 25 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedFourWires4_0 ++ cardinalityTwelveEightTiedFourWires4_1 ++ cardinalityTwelveEightTiedFourWires4_2 ++ cardinalityTwelveEightTiedFourWires4_3 ++ cardinalityTwelveEightTiedFourWires4_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK4Part1 b
  intro h
  exact cardinalityTwelveEightTiedFourOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
