import CardinalityTwelveSevenTiedFiveData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedFiveSlots_tile12 : ∀ a : Fin 256,
    cardinalityTwelveSevenTiedFiveSlots.testBit (12*256+a.val)=shapeLPSlot 12 cardinalityTwelveSevenTiedFiveShape (12*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
