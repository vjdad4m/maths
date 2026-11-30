import CardinalitySixDeepAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000

theorem sixDeepHasRouteAt23 : ∀ b : Fin 33, sixDeepHasRoute 23 b := by decide +kernel

end UnionClosedBoundary.FiniteMask
