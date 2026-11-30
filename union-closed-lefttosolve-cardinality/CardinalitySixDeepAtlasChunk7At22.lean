import CardinalitySixDeepAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000

theorem sixDeepHasRouteAt22 : ∀ b : Fin 33, sixDeepHasRoute 22 b := by decide +kernel

end UnionClosedBoundary.FiniteMask
