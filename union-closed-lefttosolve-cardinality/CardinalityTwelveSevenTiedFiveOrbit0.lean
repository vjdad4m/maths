import CardinalityTwelveSevenTiedFiveOrbit0Part0
import CardinalityTwelveSevenTiedFiveOrbit0Part1
import CardinalityTwelveSevenTiedFiveOrbit0Part2
import CardinalityTwelveSevenTiedFiveOrbit0Part3
import CardinalityTwelveSevenTiedFiveOrbit0Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFiveOrbitOK0 : ∀ b∈cardinalityTwelveSevenTiedFiveWires0, orbitChoiceValid cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedFiveWires0_0 ++ cardinalityTwelveSevenTiedFiveWires0_1 ++ cardinalityTwelveSevenTiedFiveWires0_2 ++ cardinalityTwelveSevenTiedFiveWires0_3 ++ cardinalityTwelveSevenTiedFiveWires0_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFiveOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFiveOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFiveOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFiveOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSevenTiedFiveOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
