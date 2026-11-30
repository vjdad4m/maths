import CardinalitySixDeepAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option synthInstance.maxSize 256

theorem sixDeepHasRoute10 : ∀ u : Fin 3, ∀ b : Fin 33,
    sixDeepHasRoute ⟨30+u.val,by omega⟩ b := by
  decide +kernel

end UnionClosedBoundary.FiniteMask
