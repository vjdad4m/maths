import CardinalityElevenReplayNoTriplesLeaf2Legal0
import CardinalityElevenReplayNoTriplesLeaf2Legal1
import CardinalityElevenReplayNoTriplesLeaf2Legal2
import CardinalityElevenReplayNoTriplesLeaf2Legal3
import CardinalityElevenReplayNoTriplesLeaf2Legal4
import CardinalityElevenReplayNoTriplesLeaf2Legal5
import CardinalityElevenReplayNoTriplesLeaf2Legal6
import CardinalityElevenReplayNoTriplesLeaf2Legal7
import CardinalityElevenReplayNoTriplesLeaf2Legal8
import CardinalityElevenReplayNoTriplesLeaf2Legal9
import CardinalityElevenReplayNoTriplesLeaf2Legal10
import CardinalityElevenReplayNoTriplesLeaf2Legal11
import CardinalityElevenReplayNoTriplesLeaf2Legal12

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesLeaf2Legal : ∀ p∈cardinalityElevenReplayNoTriplesRows2, strongLegal (shapeKnown 11 cardinalityElevenReplayNoTriplesShape) cardinalityElevenReplayNoTriplesFix2 p.2 := by
  intro p h
  change p∈(cardinalityElevenReplayNoTriplesLeaf2Rows0 ++ cardinalityElevenReplayNoTriplesLeaf2Rows1 ++ cardinalityElevenReplayNoTriplesLeaf2Rows2 ++ cardinalityElevenReplayNoTriplesLeaf2Rows3 ++ cardinalityElevenReplayNoTriplesLeaf2Rows4 ++ cardinalityElevenReplayNoTriplesLeaf2Rows5 ++ cardinalityElevenReplayNoTriplesLeaf2Rows6 ++ cardinalityElevenReplayNoTriplesLeaf2Rows7 ++ cardinalityElevenReplayNoTriplesLeaf2Rows8 ++ cardinalityElevenReplayNoTriplesLeaf2Rows9 ++ cardinalityElevenReplayNoTriplesLeaf2Rows10 ++ cardinalityElevenReplayNoTriplesLeaf2Rows11 ++ cardinalityElevenReplayNoTriplesLeaf2Rows12) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal12 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal11 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal10 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal9 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal8 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal7 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal6 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal5 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal4 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal3 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal2 p
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplayNoTriplesLeaf2Legal1 p
  intro h
  exact cardinalityElevenReplayNoTriplesLeaf2Legal0 p h

end UnionClosedBoundary.FiniteMask
