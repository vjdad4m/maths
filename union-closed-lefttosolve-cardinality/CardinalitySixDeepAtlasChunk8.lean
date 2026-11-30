import CardinalitySixDeepAtlasChunk8At24
import CardinalitySixDeepAtlasChunk8At25
import CardinalitySixDeepAtlasChunk8At26

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000

theorem sixDeepHasRoute8 : ∀ u : Fin 3, ∀ b : Fin 33,
    sixDeepHasRoute ⟨24+u.val,by omega⟩ b := by
  intro u b
  rcases (show u=0∨u=1∨u=2 by omega) with rfl|rfl|rfl
  · exact sixDeepHasRouteAt24 b
  · exact sixDeepHasRouteAt25 b
  · exact sixDeepHasRouteAt26 b

end UnionClosedBoundary.FiniteMask
