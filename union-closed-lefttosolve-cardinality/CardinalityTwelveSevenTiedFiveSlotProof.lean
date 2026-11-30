import CardinalityTwelveSevenTiedFiveSlotTile0
import CardinalityTwelveSevenTiedFiveSlotTile1
import CardinalityTwelveSevenTiedFiveSlotTile2
import CardinalityTwelveSevenTiedFiveSlotTile3
import CardinalityTwelveSevenTiedFiveSlotTile4
import CardinalityTwelveSevenTiedFiveSlotTile5
import CardinalityTwelveSevenTiedFiveSlotTile6
import CardinalityTwelveSevenTiedFiveSlotTile7
import CardinalityTwelveSevenTiedFiveSlotTile8
import CardinalityTwelveSevenTiedFiveSlotTile9
import CardinalityTwelveSevenTiedFiveSlotTile10
import CardinalityTwelveSevenTiedFiveSlotTile11
import CardinalityTwelveSevenTiedFiveSlotTile12
import CardinalityTwelveSevenTiedFiveSlotTile13
import CardinalityTwelveSevenTiedFiveSlotTile14
import CardinalityTwelveSevenTiedFiveSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFiveSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenTiedFiveSlots_tile15 a

end UnionClosedBoundary.FiniteMask
