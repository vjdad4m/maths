import CardinalityElevenOverlapDisjointTripleOrbit2Part0
import CardinalityElevenOverlapDisjointTripleOrbit2Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenOverlapDisjointTripleOrbitOK2 : ∀ b∈cardinalityElevenOverlapDisjointTripleWires2, orbitChoiceValid cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix2 800 b := by
  intro b h
  change b ∈ (cardinalityElevenOverlapDisjointTripleWires2_0 ++ cardinalityElevenOverlapDisjointTripleWires2_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOverlapDisjointTripleOrbitOK2Part1 b
  intro h
  exact cardinalityElevenOverlapDisjointTripleOrbitOK2Part0 b h

end UnionClosedBoundary.FiniteMask
