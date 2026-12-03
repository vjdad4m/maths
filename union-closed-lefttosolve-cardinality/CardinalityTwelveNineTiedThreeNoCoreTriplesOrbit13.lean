import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit13Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit13Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK13 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires13, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix13 177 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK13Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK13Part0 b h

end UnionClosedBoundary.FiniteMask
