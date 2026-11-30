import CardinalityElevenReplayNoTriplesLeaf2Rows

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesLeaf2Legal7 : ∀ p∈cardinalityElevenReplayNoTriplesLeaf2Rows7, strongLegal (shapeKnown 11 cardinalityElevenReplayNoTriplesShape) cardinalityElevenReplayNoTriplesFix2 p.2 := by decide +kernel
theorem cardinalityElevenReplayNoTriplesLeaf2Distinct7 : ∀ p∈cardinalityElevenReplayNoTriplesLeaf2Rows7, fastStrongNodup p.2 := by decide +kernel
end UnionClosedBoundary.FiniteMask
