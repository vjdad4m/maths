import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part3
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part4
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part5
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part6
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part7
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part8
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part9
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part10
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part11
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part12
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part13
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part14
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part15
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part16
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit2Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires2, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix2 31 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_8 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_9 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_10 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_11 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_12 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_13 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_14 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_15 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_16 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_17) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part17 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part16 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part15 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part14 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part13 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part12 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part11 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part10 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part9 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK2Part0 b h

end UnionClosedBoundary.FiniteMask
