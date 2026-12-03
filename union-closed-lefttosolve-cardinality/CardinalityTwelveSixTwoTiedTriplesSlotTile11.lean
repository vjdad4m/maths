import CardinalityTwelveSixTwoTiedTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSixTwoTiedTriplesSlots_tile11 : ∀ a : Fin 256,
    cardinalityTwelveSixTwoTiedTriplesSlots.testBit (11*256+a.val)=shapeLPSlot 12 cardinalityTwelveSixTwoTiedTriplesShape (11*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
