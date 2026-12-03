import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part3
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part4
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part5
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part6
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part7
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit7Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires7, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix7 51 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_8) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK7Part0 b h

end UnionClosedBoundary.FiniteMask
