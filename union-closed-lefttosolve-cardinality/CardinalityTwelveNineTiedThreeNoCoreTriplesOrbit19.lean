import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit19Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit19Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK19 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires19, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix19 209 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK19Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK19Part0 b h

end UnionClosedBoundary.FiniteMask
