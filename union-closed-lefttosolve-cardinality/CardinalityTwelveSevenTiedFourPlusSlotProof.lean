import CardinalityTwelveSevenTiedFourPlusSlotTile0
import CardinalityTwelveSevenTiedFourPlusSlotTile1
import CardinalityTwelveSevenTiedFourPlusSlotTile2
import CardinalityTwelveSevenTiedFourPlusSlotTile3
import CardinalityTwelveSevenTiedFourPlusSlotTile4
import CardinalityTwelveSevenTiedFourPlusSlotTile5
import CardinalityTwelveSevenTiedFourPlusSlotTile6
import CardinalityTwelveSevenTiedFourPlusSlotTile7
import CardinalityTwelveSevenTiedFourPlusSlotTile8
import CardinalityTwelveSevenTiedFourPlusSlotTile9
import CardinalityTwelveSevenTiedFourPlusSlotTile10
import CardinalityTwelveSevenTiedFourPlusSlotTile11
import CardinalityTwelveSevenTiedFourPlusSlotTile12
import CardinalityTwelveSevenTiedFourPlusSlotTile13
import CardinalityTwelveSevenTiedFourPlusSlotTile14
import CardinalityTwelveSevenTiedFourPlusSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFourPlusSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourPlusSlots_tile15 a

end UnionClosedBoundary.FiniteMask
