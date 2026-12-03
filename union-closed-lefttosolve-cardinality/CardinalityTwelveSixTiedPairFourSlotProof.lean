import CardinalityTwelveSixTiedPairFourSlotTile0
import CardinalityTwelveSixTiedPairFourSlotTile1
import CardinalityTwelveSixTiedPairFourSlotTile2
import CardinalityTwelveSixTiedPairFourSlotTile3
import CardinalityTwelveSixTiedPairFourSlotTile4
import CardinalityTwelveSixTiedPairFourSlotTile5
import CardinalityTwelveSixTiedPairFourSlotTile6
import CardinalityTwelveSixTiedPairFourSlotTile7
import CardinalityTwelveSixTiedPairFourSlotTile8
import CardinalityTwelveSixTiedPairFourSlotTile9
import CardinalityTwelveSixTiedPairFourSlotTile10
import CardinalityTwelveSixTiedPairFourSlotTile11
import CardinalityTwelveSixTiedPairFourSlotTile12
import CardinalityTwelveSixTiedPairFourSlotTile13
import CardinalityTwelveSixTiedPairFourSlotTile14
import CardinalityTwelveSixTiedPairFourSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTiedPairFourSlots_ok : binaryLPSlots 12 cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile0 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile1 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile2 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile3 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile4 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile5 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile6 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile7 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile8 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile9 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile10 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile11 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile12 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile13 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile14 a
  · rw [e]; exact cardinalityTwelveSixTiedPairFourSlots_tile15 a

end UnionClosedBoundary.FiniteMask
