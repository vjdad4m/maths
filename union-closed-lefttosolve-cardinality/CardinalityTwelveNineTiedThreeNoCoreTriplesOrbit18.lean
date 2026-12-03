import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit18Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit18Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit18Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit18Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK18 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires18, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix18 213 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK18Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK18Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK18Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK18Part0 b h

end UnionClosedBoundary.FiniteMask
