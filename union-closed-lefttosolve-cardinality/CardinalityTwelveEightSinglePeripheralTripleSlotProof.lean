import CardinalityTwelveEightSinglePeripheralTripleSlotTile0
import CardinalityTwelveEightSinglePeripheralTripleSlotTile1
import CardinalityTwelveEightSinglePeripheralTripleSlotTile2
import CardinalityTwelveEightSinglePeripheralTripleSlotTile3
import CardinalityTwelveEightSinglePeripheralTripleSlotTile4
import CardinalityTwelveEightSinglePeripheralTripleSlotTile5
import CardinalityTwelveEightSinglePeripheralTripleSlotTile6
import CardinalityTwelveEightSinglePeripheralTripleSlotTile7
import CardinalityTwelveEightSinglePeripheralTripleSlotTile8
import CardinalityTwelveEightSinglePeripheralTripleSlotTile9
import CardinalityTwelveEightSinglePeripheralTripleSlotTile10
import CardinalityTwelveEightSinglePeripheralTripleSlotTile11
import CardinalityTwelveEightSinglePeripheralTripleSlotTile12
import CardinalityTwelveEightSinglePeripheralTripleSlotTile13
import CardinalityTwelveEightSinglePeripheralTripleSlotTile14
import CardinalityTwelveEightSinglePeripheralTripleSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleSlots_ok : binaryLPSlots 12 cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile0 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile1 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile2 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile3 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile4 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile5 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile6 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile7 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile8 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile9 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile10 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile11 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile12 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile13 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile14 a
  · rw [e]; exact cardinalityTwelveEightSinglePeripheralTripleSlots_tile15 a

end UnionClosedBoundary.FiniteMask
