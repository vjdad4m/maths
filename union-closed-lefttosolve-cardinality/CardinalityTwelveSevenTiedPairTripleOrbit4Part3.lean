import CardinalityTwelveSevenTiedPairTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires4_3, orbitChoiceSorted cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix4 391 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK4Part3 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires4_3, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix4 391 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
