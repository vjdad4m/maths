import CardinalityTwelveSevenTiedPairTripleSlotTile0
import CardinalityTwelveSevenTiedPairTripleSlotTile1
import CardinalityTwelveSevenTiedPairTripleSlotTile2
import CardinalityTwelveSevenTiedPairTripleSlotTile3
import CardinalityTwelveSevenTiedPairTripleSlotTile4
import CardinalityTwelveSevenTiedPairTripleSlotTile5
import CardinalityTwelveSevenTiedPairTripleSlotTile6
import CardinalityTwelveSevenTiedPairTripleSlotTile7
import CardinalityTwelveSevenTiedPairTripleSlotTile8
import CardinalityTwelveSevenTiedPairTripleSlotTile9
import CardinalityTwelveSevenTiedPairTripleSlotTile10
import CardinalityTwelveSevenTiedPairTripleSlotTile11
import CardinalityTwelveSevenTiedPairTripleSlotTile12
import CardinalityTwelveSevenTiedPairTripleSlotTile13
import CardinalityTwelveSevenTiedPairTripleSlotTile14
import CardinalityTwelveSevenTiedPairTripleSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleSlots_ok : binaryLPSlots 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSevenTiedPairTripleSlots_tile15 a

end UnionClosedBoundary.FiniteMask
