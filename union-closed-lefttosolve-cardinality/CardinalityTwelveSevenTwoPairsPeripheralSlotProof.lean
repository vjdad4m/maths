import CardinalityTwelveSevenTwoPairsPeripheralSlotTile0
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile1
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile2
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile3
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile4
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile5
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile6
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile7
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile8
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile9
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile10
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile11
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile12
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile13
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile14
import CardinalityTwelveSevenTwoPairsPeripheralSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenTwoPairsPeripheralSlots_tile15 a

end UnionClosedBoundary.FiniteMask
