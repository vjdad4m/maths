import CardinalityElevenOverlapDisjointTripleOrbit1Part0
import CardinalityElevenOverlapDisjointTripleOrbit1Part1
import CardinalityElevenOverlapDisjointTripleOrbit1Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenOverlapDisjointTripleOrbitOK1 : ∀ b∈cardinalityElevenOverlapDisjointTripleWires1, orbitChoiceValid cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleFix1 296 b := by
  intro b h
  change b ∈ (cardinalityElevenOverlapDisjointTripleWires1_0 ++ cardinalityElevenOverlapDisjointTripleWires1_1 ++ cardinalityElevenOverlapDisjointTripleWires1_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOverlapDisjointTripleOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOverlapDisjointTripleOrbitOK1Part1 b
  intro h
  exact cardinalityElevenOverlapDisjointTripleOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
