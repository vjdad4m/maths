import CardinalityTwelveSevenTiedPairTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires9_1, orbitChoiceSorted cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix9 51 b := by
  decide +kernel

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK9Part1 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires9_1, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix9 51 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
