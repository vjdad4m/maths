import CardinalitySixDeepAtlasChunk7At21
import CardinalitySixDeepAtlasChunk7At22
import CardinalitySixDeepAtlasChunk7At23

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000

theorem sixDeepHasRoute7 : ∀ u : Fin 3, ∀ b : Fin 33,
    sixDeepHasRoute ⟨21+u.val,by omega⟩ b := by
  intro u b
  rcases (show u=0∨u=1∨u=2 by omega) with rfl|rfl|rfl
  · exact sixDeepHasRouteAt21 b
  · exact sixDeepHasRouteAt22 b
  · exact sixDeepHasRouteAt23 b

end UnionClosedBoundary.FiniteMask
