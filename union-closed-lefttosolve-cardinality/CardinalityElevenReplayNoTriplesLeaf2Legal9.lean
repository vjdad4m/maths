import CardinalityElevenReplayNoTriplesLeaf2Rows

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesLeaf2Legal9 : ∀ p∈cardinalityElevenReplayNoTriplesLeaf2Rows9, strongLegal (shapeKnown 11 cardinalityElevenReplayNoTriplesShape) cardinalityElevenReplayNoTriplesFix2 p.2 := by decide +kernel
theorem cardinalityElevenReplayNoTriplesLeaf2Distinct9 : ∀ p∈cardinalityElevenReplayNoTriplesLeaf2Rows9, fastStrongNodup p.2 := by decide +kernel
end UnionClosedBoundary.FiniteMask
