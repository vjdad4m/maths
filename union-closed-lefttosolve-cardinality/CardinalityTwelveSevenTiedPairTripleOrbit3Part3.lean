import CardinalityTwelveSevenTiedPairTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires3_3, orbitChoiceSorted cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix3 15 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK3Part3 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires3_3, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix3 15 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
