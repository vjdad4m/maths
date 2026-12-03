import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit9Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit9Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit9Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit9Part3
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit9Part4
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit9Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires9, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix9 113 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_5) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part0 b h

end UnionClosedBoundary.FiniteMask
