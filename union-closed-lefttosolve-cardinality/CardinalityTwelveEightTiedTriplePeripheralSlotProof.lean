import CardinalityTwelveEightTiedTriplePeripheralSlotTile0
import CardinalityTwelveEightTiedTriplePeripheralSlotTile1
import CardinalityTwelveEightTiedTriplePeripheralSlotTile2
import CardinalityTwelveEightTiedTriplePeripheralSlotTile3
import CardinalityTwelveEightTiedTriplePeripheralSlotTile4
import CardinalityTwelveEightTiedTriplePeripheralSlotTile5
import CardinalityTwelveEightTiedTriplePeripheralSlotTile6
import CardinalityTwelveEightTiedTriplePeripheralSlotTile7
import CardinalityTwelveEightTiedTriplePeripheralSlotTile8
import CardinalityTwelveEightTiedTriplePeripheralSlotTile9
import CardinalityTwelveEightTiedTriplePeripheralSlotTile10
import CardinalityTwelveEightTiedTriplePeripheralSlotTile11
import CardinalityTwelveEightTiedTriplePeripheralSlotTile12
import CardinalityTwelveEightTiedTriplePeripheralSlotTile13
import CardinalityTwelveEightTiedTriplePeripheralSlotTile14
import CardinalityTwelveEightTiedTriplePeripheralSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedTriplePeripheralSlots_ok : binaryLPSlots 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile0 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile1 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile2 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile3 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile4 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile5 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile6 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile7 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile8 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile9 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile10 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile11 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile12 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile13 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile14 a
  · rw [e]; exact cardinalityTwelveEightTiedTriplePeripheralSlots_tile15 a

end UnionClosedBoundary.FiniteMask
