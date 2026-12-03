import CardinalityTwelveNineTiedThreeNoCoreTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_3, orbitChoiceSorted cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix18 213 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK18Part3 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_3, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix18 213 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
