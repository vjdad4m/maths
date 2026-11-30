import CardinalityTwelveEightTiedFourOrbit1Part0
import CardinalityTwelveEightTiedFourOrbit1Part1
import CardinalityTwelveEightTiedFourOrbit1Part2
import CardinalityTwelveEightTiedFourOrbit1Part3
import CardinalityTwelveEightTiedFourOrbit1Part4
import CardinalityTwelveEightTiedFourOrbit1Part5
import CardinalityTwelveEightTiedFourOrbit1Part6
import CardinalityTwelveEightTiedFourOrbit1Part7
import CardinalityTwelveEightTiedFourOrbit1Part8
import CardinalityTwelveEightTiedFourOrbit1Part9

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedFourOrbitOK1 : ∀ b∈cardinalityTwelveEightTiedFourWires1, orbitChoiceValid cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix1 15 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightTiedFourWires1_0 ++ cardinalityTwelveEightTiedFourWires1_1 ++ cardinalityTwelveEightTiedFourWires1_2 ++ cardinalityTwelveEightTiedFourWires1_3 ++ cardinalityTwelveEightTiedFourWires1_4 ++ cardinalityTwelveEightTiedFourWires1_5 ++ cardinalityTwelveEightTiedFourWires1_6 ++ cardinalityTwelveEightTiedFourWires1_7 ++ cardinalityTwelveEightTiedFourWires1_8 ++ cardinalityTwelveEightTiedFourWires1_9) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightTiedFourOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveEightTiedFourOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
