import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile0
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile1
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile2
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile3
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile4
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile5
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile6
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile7
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile8
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile9
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile10
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile11
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile12
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile13
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile14
import CardinalityTwelveNineTiedThreeNoCoreTriplesSlotTile15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_ok : binaryLPSlots 12 cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesSlots := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 by omega) with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile0 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile1 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile2 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile3 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile4 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile5 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile6 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile7 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile8 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile9 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile10 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile11 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile12 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile13 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile14 a
  · rw [e]; exact cardinalityTwelveNineTiedThreeNoCoreTriplesSlots_tile15 a

end UnionClosedBoundary.FiniteMask
