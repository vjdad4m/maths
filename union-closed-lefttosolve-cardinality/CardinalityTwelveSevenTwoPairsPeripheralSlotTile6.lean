import CardinalityTwelveSevenTwoPairsPeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralSlots_tile6 : ∀ a : Fin 256,
    cardinalityTwelveSevenTwoPairsPeripheralSlots.testBit (6*256+a.val)=shapeLPSlot 12 cardinalityTwelveSevenTwoPairsPeripheralShape (6*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
