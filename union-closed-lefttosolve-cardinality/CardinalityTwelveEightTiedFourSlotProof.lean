import CardinalityTwelveEightTiedFourSlotTile0
import CardinalityTwelveEightTiedFourSlotTile1
import CardinalityTwelveEightTiedFourSlotTile2
import CardinalityTwelveEightTiedFourSlotTile3
import CardinalityTwelveEightTiedFourSlotTile4
import CardinalityTwelveEightTiedFourSlotTile5
import CardinalityTwelveEightTiedFourSlotTile6
import CardinalityTwelveEightTiedFourSlotTile7
import CardinalityTwelveEightTiedFourSlotTile8
import CardinalityTwelveEightTiedFourSlotTile9
import CardinalityTwelveEightTiedFourSlotTile10
import CardinalityTwelveEightTiedFourSlotTile11
import CardinalityTwelveEightTiedFourSlotTile12
import CardinalityTwelveEightTiedFourSlotTile13
import CardinalityTwelveEightTiedFourSlotTile14
import CardinalityTwelveEightTiedFourSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedFourSlots_ok : binaryLPSlots 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile0 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile1 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile2 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile3 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile4 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile5 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile6 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile7 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile8 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile9 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile10 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile11 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile12 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile13 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile14 a
  · rw [e]; exact cardinalityTwelveEightTiedFourSlots_tile15 a

end UnionClosedBoundary.FiniteMask
