import CardinalityTwelveSevenTiedTripleTwoPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_tile12 : ∀ a : Fin 256,
    cardinalityTwelveSevenTiedTripleTwoPeripheralSlots.testBit (12*256+a.val)=shapeLPSlot 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape (12*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
