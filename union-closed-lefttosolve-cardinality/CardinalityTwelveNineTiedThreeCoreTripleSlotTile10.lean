import CardinalityTwelveNineTiedThreeCoreTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleSlots_tile10 : ∀ a : Fin 256,
    cardinalityTwelveNineTiedThreeCoreTripleSlots.testBit (10*256+a.val)=shapeLPSlot 12 cardinalityTwelveNineTiedThreeCoreTripleShape (10*256+a.val) := by
  decide +kernel
end UnionClosedBoundary.FiniteMask
