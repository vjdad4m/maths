import CardinalityTwelveEightTiedTriplePeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightTiedTriplePeripheralSlots_tile7 : ∀ a : Fin 256,
    cardinalityTwelveEightTiedTriplePeripheralSlots.testBit (7*256+a.val)=shapeLPSlot 12 cardinalityTwelveEightTiedTriplePeripheralShape (7*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
