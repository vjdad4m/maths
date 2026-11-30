import CardinalityElevenOverlapDisjointTripleOrbit0Part0
import CardinalityElevenOverlapDisjointTripleOrbit0Part1
import CardinalityElevenOverlapDisjointTripleOrbit0Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenOverlapDisjointTripleOrbitOK0 : ∀ b∈cardinalityElevenOverlapDisjointTripleWires0, orbitChoiceValid cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix0 290 b := by
  intro b h
  change b ∈ (cardinalityElevenOverlapDisjointTripleWires0_0 ++ cardinalityElevenOverlapDisjointTripleWires0_1 ++ cardinalityElevenOverlapDisjointTripleWires0_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOverlapDisjointTripleOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOverlapDisjointTripleOrbitOK0Part1 b
  intro h
  exact cardinalityElevenOverlapDisjointTripleOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
