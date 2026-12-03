import CardinalityTwelveNineTiedThreeNoCoreTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_3, orbitChoiceSorted cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix9 113 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK9Part3 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_3, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix9 113 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
