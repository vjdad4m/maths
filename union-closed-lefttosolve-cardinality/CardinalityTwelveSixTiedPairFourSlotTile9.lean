import CardinalityTwelveSixTiedPairFourData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTiedPairFourSlots_tile9 : ∀ a : Fin 256,
    cardinalityTwelveSixTiedPairFourSlots.testBit (9*256+a.val)=shapeLPSlot 12 cardinalityTwelveSixTiedPairFourShape (9*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
