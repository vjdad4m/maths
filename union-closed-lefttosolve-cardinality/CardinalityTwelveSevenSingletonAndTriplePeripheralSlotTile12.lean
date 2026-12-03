import CardinalityTwelveSevenSingletonAndTriplePeripheralData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_tile12 : ∀ a : Fin 256,
    cardinalityTwelveSevenSingletonAndTriplePeripheralSlots.testBit (12*256+a.val)=shapeLPSlot 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape (12*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
