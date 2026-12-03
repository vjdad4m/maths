import CardinalityTwelveSixTwoTiedTriplesSlotTile0
import CardinalityTwelveSixTwoTiedTriplesSlotTile1
import CardinalityTwelveSixTwoTiedTriplesSlotTile2
import CardinalityTwelveSixTwoTiedTriplesSlotTile3
import CardinalityTwelveSixTwoTiedTriplesSlotTile4
import CardinalityTwelveSixTwoTiedTriplesSlotTile5
import CardinalityTwelveSixTwoTiedTriplesSlotTile6
import CardinalityTwelveSixTwoTiedTriplesSlotTile7
import CardinalityTwelveSixTwoTiedTriplesSlotTile8
import CardinalityTwelveSixTwoTiedTriplesSlotTile9
import CardinalityTwelveSixTwoTiedTriplesSlotTile10
import CardinalityTwelveSixTwoTiedTriplesSlotTile11
import CardinalityTwelveSixTwoTiedTriplesSlotTile12
import CardinalityTwelveSixTwoTiedTriplesSlotTile13
import CardinalityTwelveSixTwoTiedTriplesSlotTile14
import CardinalityTwelveSixTwoTiedTriplesSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTwoTiedTriplesSlots_ok : binaryLPSlots 12 cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSixTwoTiedTriplesSlots_tile15 a

end UnionClosedBoundary.FiniteMask
