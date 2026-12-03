import CardinalityTwelveNineTiedThreeRootData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeRootOK4 : ∀ b∈cardinalityTwelveNineTiedThreeRootWires4, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b := by
  have fast : ∀ b∈cardinalityTwelveNineTiedThreeRootWires4, orbitChoiceSorted cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b := by decide +kernel
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)

end UnionClosedBoundary.FiniteMask
