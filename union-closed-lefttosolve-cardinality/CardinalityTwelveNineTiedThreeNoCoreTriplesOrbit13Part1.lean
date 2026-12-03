import CardinalityTwelveNineTiedThreeNoCoreTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_1, orbitChoiceSorted cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix13 177 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK13Part1 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_1, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix13 177 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
