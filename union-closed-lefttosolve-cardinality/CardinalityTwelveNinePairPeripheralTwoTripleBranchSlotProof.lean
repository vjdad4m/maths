import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile0
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile1
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile2
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile3
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile4
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile5
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile6
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile7
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile8
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile9
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile10
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile11
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile12
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile13
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile14
import CardinalityTwelveNinePairPeripheralTwoTripleBranchSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_ok : binaryLPSlots 12 cardinalityTwelveNinePairPeripheralTwoTripleBranchShape cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile0 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile1 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile2 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile3 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile4 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile5 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile6 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile7 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile8 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile9 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile10 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile11 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile12 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile13 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile14 a
  · rw [e]; exact cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots_tile15 a

end UnionClosedBoundary.FiniteMask
