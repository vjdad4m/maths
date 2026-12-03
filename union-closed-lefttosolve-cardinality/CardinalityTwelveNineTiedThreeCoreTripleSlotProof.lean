import CardinalityTwelveNineTiedThreeCoreTripleSlotTile0
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile1
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile2
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile3
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile4
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile5
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile6
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile7
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile8
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile9
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile10
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile11
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile12
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile13
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile14
import CardinalityTwelveNineTiedThreeCoreTripleSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleSlots_ok : binaryLPSlots 12 cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile0 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile1 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile2 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile3 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile4 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile5 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile6 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile7 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile8 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile9 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile10 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile11 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile12 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile13 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile14 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeCoreTripleSlots_tile15 a

end UnionClosedBoundary.FiniteMask
