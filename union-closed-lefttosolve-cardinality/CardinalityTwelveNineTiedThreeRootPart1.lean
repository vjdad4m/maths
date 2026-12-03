import CardinalityTwelveNineTiedThreeRootData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeRootOK1 : ∀ b∈cardinalityTwelveNineTiedThreeRootWires1, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b := by
  have fast : ∀ b∈cardinalityTwelveNineTiedThreeRootWires1, orbitChoiceSorted cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b := by decide +kernel
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)

end UnionClosedBoundary.FiniteMask
