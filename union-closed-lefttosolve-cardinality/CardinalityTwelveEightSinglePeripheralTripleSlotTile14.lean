import CardinalityTwelveEightSinglePeripheralTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleSlots_tile14 : ∀ a : Fin 256,
    cardinalityTwelveEightSinglePeripheralTripleSlots.testBit (14*256+a.val)=shapeLPSlot 12 cardinalityTwelveEightSinglePeripheralTripleShape (14*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
