import CardinalityElevenOverlapDisjointTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenOverlapDisjointTripleWires1_0, orbitChoiceSorted cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix1 296 b := by
  decide +kernel

theorem cardinalityElevenOverlapDisjointTripleOrbitOK1Part0 : ∀ b∈cardinalityElevenOverlapDisjointTripleWires1_0, orbitChoiceValid cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix1 296 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
