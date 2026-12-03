import CardinalityTwelveSevenTiedPairTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleSlots_tile13 : ∀ a : Fin 256,
    cardinalityTwelveSevenTiedPairTripleSlots.testBit (13*256+a.val)=shapeLPSlot 12 cardinalityTwelveSevenTiedPairTripleShape (13*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
