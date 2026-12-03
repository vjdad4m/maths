import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile0
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile1
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile2
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile3
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile4
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile5
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile6
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile7
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile8
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile9
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile10
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile11
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile12
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile13
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile14
import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile15 a

end UnionClosedBoundary.FiniteMask
