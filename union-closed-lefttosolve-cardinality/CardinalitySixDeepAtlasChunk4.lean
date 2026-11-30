import CardinalitySixDeepAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option synthInstance.maxSize 256

theorem sixDeepHasRoute4 : ∀ u : Fin 3, ∀ b : Fin 33,
    sixDeepHasRoute ⟨12+u.val,by omega⟩ b := by
  decide +kernel

end UnionClosedBoundary.FiniteMask
