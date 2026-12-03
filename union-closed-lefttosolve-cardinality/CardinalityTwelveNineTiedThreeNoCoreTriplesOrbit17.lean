import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit17Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit17Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit17Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit17Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK17 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires17, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix17 85 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK17Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK17Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK17Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK17Part0 b h

end UnionClosedBoundary.FiniteMask
