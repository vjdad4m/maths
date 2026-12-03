import CardinalityTwelveNineTiedThreeCoreTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires5_4, orbitChoiceSorted cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix5 27 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part4 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires5_4, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix5 27 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
