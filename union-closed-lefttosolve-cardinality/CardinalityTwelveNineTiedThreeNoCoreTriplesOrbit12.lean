import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit12Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit12Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit12Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit12Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK12 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires12, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix12 181 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK12Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK12Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK12Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK12Part0 b h

end UnionClosedBoundary.FiniteMask
