import CardinalitySevenNearData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 46000
set_option maxHeartbeats 19000000
set_option synthInstance.maxSize 256

theorem sevenNearHasRoute10 : ∀ u : Fin 5,
    sevenNearHasRoute ⟨50+u.val,by omega⟩ := by
  decide +kernel

end UnionClosedBoundary.FiniteMask
