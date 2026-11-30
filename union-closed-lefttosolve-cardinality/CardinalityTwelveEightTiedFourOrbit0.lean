import CardinalityTwelveEightTiedFourOrbit0Part0
import CardinalityTwelveEightTiedFourOrbit0Part1
import CardinalityTwelveEightTiedFourOrbit0Part2
import CardinalityTwelveEightTiedFourOrbit0Part3
import CardinalityTwelveEightTiedFourOrbit0Part4
import CardinalityTwelveEightTiedFourOrbit0Part5
import CardinalityTwelveEightTiedFourOrbit0Part6
import CardinalityTwelveEightTiedFourOrbit0Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedFourOrbitOK0 : ∀ b∈cardinalityTwelveEightTiedFourWires0, orbitChoiceValid cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedFourWires0_0 ++ cardinalityTwelveEightTiedFourWires0_1 ++ cardinalityTwelveEightTiedFourWires0_2 ++ cardinalityTwelveEightTiedFourWires0_3 ++ cardinalityTwelveEightTiedFourWires0_4 ++ cardinalityTwelveEightTiedFourWires0_5 ++ cardinalityTwelveEightTiedFourWires0_6 ++ cardinalityTwelveEightTiedFourWires0_7) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveEightTiedFourOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
