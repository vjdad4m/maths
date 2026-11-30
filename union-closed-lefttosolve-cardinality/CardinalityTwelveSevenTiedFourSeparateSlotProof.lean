import CardinalityTwelveSevenTiedFourSeparateSlotTile0
import CardinalityTwelveSevenTiedFourSeparateSlotTile1
import CardinalityTwelveSevenTiedFourSeparateSlotTile2
import CardinalityTwelveSevenTiedFourSeparateSlotTile3
import CardinalityTwelveSevenTiedFourSeparateSlotTile4
import CardinalityTwelveSevenTiedFourSeparateSlotTile5
import CardinalityTwelveSevenTiedFourSeparateSlotTile6
import CardinalityTwelveSevenTiedFourSeparateSlotTile7
import CardinalityTwelveSevenTiedFourSeparateSlotTile8
import CardinalityTwelveSevenTiedFourSeparateSlotTile9
import CardinalityTwelveSevenTiedFourSeparateSlotTile10
import CardinalityTwelveSevenTiedFourSeparateSlotTile11
import CardinalityTwelveSevenTiedFourSeparateSlotTile12
import CardinalityTwelveSevenTiedFourSeparateSlotTile13
import CardinalityTwelveSevenTiedFourSeparateSlotTile14
import CardinalityTwelveSevenTiedFourSeparateSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFourSeparateSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenTiedFourSeparateSlots_tile15 a

end UnionClosedBoundary.FiniteMask
