import CardinalityTwelveSevenTiedFourPlusOrbit0Part0
import CardinalityTwelveSevenTiedFourPlusOrbit0Part1
import CardinalityTwelveSevenTiedFourPlusOrbit0Part2
import CardinalityTwelveSevenTiedFourPlusOrbit0Part3
import CardinalityTwelveSevenTiedFourPlusOrbit0Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFourPlusOrbitOK0 : ∀ b∈cardinalityTwelveSevenTiedFourPlusWires0, orbitChoiceValid cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedFourPlusWires0_0 ++ cardinalityTwelveSevenTiedFourPlusWires0_1 ++ cardinalityTwelveSevenTiedFourPlusWires0_2 ++ cardinalityTwelveSevenTiedFourPlusWires0_3 ++ cardinalityTwelveSevenTiedFourPlusWires0_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFourPlusOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFourPlusOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFourPlusOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedFourPlusOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSevenTiedFourPlusOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
