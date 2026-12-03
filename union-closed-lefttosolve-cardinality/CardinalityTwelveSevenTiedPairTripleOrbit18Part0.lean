import CardinalityTwelveSevenTiedPairTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires18_0, orbitChoiceSorted cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix18 56 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK18Part0 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires18_0, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix18 56 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
