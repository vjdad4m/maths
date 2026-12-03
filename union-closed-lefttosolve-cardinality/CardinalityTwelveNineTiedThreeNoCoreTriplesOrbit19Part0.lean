import CardinalityTwelveNineTiedThreeNoCoreTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_0, orbitChoiceSorted cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix19 209 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK19Part0 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_0, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix19 209 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
