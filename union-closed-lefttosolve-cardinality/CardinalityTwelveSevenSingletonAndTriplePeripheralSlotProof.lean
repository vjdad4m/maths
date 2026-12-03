import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile0
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile1
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile2
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile3
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile4
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile5
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile6
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile7
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile8
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile9
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile10
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile11
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile12
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile13
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile14
import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile15 a

end UnionClosedBoundary.FiniteMask
