import CardinalityElevenOverlapDisjointTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenOverlapDisjointTripleWires0_0, orbitChoiceSorted cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix0 290 b := by
  decide +kernel

theorem cardinalityElevenOverlapDisjointTripleOrbitOK0Part0 : ∀ b∈cardinalityElevenOverlapDisjointTripleWires0_0, orbitChoiceValid cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix0 290 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
