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
import CardinalityElevenReplayNoTriplesLeaf2Tile0
import CardinalityElevenReplayNoTriplesLeaf2Tile1
import CardinalityElevenReplayNoTriplesLeaf2Tile2
import CardinalityElevenReplayNoTriplesLeaf2Tile3
import CardinalityElevenReplayNoTriplesLeaf2Tile4
import CardinalityElevenReplayNoTriplesLeaf2Tile5
import CardinalityElevenReplayNoTriplesLeaf2Tile6
import CardinalityElevenReplayNoTriplesLeaf2Tile7
import CardinalityElevenReplayNoTriplesLeaf2Legal
import CardinalityElevenReplayNoTriplesLeaf2Distinct

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private def vals : List ℤ := [-119, -35, -35, -50, -35, -50, -50, -174]
private theorem tile_value (t : ℕ) (ht : t∈range 8) :
    elevenStrongTile cardinalityElevenReplayNoTriplesSlots cardinalityElevenReplayNoTriplesRows2 t=vals[t]! := by
  have u := mem_range.mp ht
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile0
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile1
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile2
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile3
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile4
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile5
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile6
  · exact cardinalityElevenReplayNoTriplesLeaf2Tile7

private theorem gap : strongComboRhs cardinalityElevenReplayNoTriplesRows2 < elevenStrongLower cardinalityElevenReplayNoTriplesSlots cardinalityElevenReplayNoTriplesRows2 := by
  rw [elevenStrongLower_eq_tiles,
    show (∑ t∈range 8,elevenStrongTile cardinalityElevenReplayNoTriplesSlots cardinalityElevenReplayNoTriplesRows2 t)=(∑ t∈range 8,vals[t]!) from sum_congr rfl tile_value,
    show (∑ t∈range 8,vals[t]!)=(-548:ℤ) by decide +kernel]
  decide +kernel

def cardinalityElevenReplayNoTriplesNode2 : StrongShapeUnsat 11 cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix2 :=
  .leaf cardinalityElevenReplayNoTriplesRows2 (strongPass_from_elevenStrong cardinalityElevenReplayNoTriplesShape (shapeKnown 11 cardinalityElevenReplayNoTriplesShape) cardinalityElevenReplayNoTriplesFix2
    cardinalityElevenReplayNoTriplesRows2 cardinalityElevenReplayNoTriplesSlots cardinalityElevenReplayNoTriplesSlots_ok cardinalityElevenReplayNoTriplesLeaf2Legal cardinalityElevenReplayNoTriplesLeaf2Distinct gap)

#print axioms cardinalityElevenReplayNoTriplesNode2
end UnionClosedBoundary.FiniteMask
