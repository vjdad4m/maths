import CardinalityTwelveSixTiedSixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTiedSixSlots_tile13 : ∀ a : Fin 256,
    cardinalityTwelveSixTiedSixSlots.testBit (13*256+a.val)=shapeLPSlot 12 cardinalityTwelveSixTiedSixShape (13*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
