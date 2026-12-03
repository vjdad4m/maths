import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part3
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part4
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part5
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part6
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part7
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part8
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part9
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part10
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part11
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part12
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part13
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part14
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part15
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part16
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit1Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires1, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix1 15 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_8 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_9 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_10 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_11 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_12 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_13 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_14 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_15 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_16 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_17) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
