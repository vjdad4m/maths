import CardinalityTwelveSixTiedSixSlotTile0
import CardinalityTwelveSixTiedSixSlotTile1
import CardinalityTwelveSixTiedSixSlotTile2
import CardinalityTwelveSixTiedSixSlotTile3
import CardinalityTwelveSixTiedSixSlotTile4
import CardinalityTwelveSixTiedSixSlotTile5
import CardinalityTwelveSixTiedSixSlotTile6
import CardinalityTwelveSixTiedSixSlotTile7
import CardinalityTwelveSixTiedSixSlotTile8
import CardinalityTwelveSixTiedSixSlotTile9
import CardinalityTwelveSixTiedSixSlotTile10
import CardinalityTwelveSixTiedSixSlotTile11
import CardinalityTwelveSixTiedSixSlotTile12
import CardinalityTwelveSixTiedSixSlotTile13
import CardinalityTwelveSixTiedSixSlotTile14
import CardinalityTwelveSixTiedSixSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTiedSixSlots_ok : binaryLPSlots 12 cardinalityTwelveSixTiedSixShape cardinalityTwelveSixTiedSixSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSixTiedSixSlots_tile15 a

end UnionClosedBoundary.FiniteMask
