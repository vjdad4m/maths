import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part3
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part4
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part5
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part6
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part7
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit8Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires8, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix8 115 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_8) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK8Part0 b h

end UnionClosedBoundary.FiniteMask
