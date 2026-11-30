import CardinalitySevenBandData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 47000
set_option maxHeartbeats 20000000

theorem sevenBandBoard0Part3 : ∀ u : Fin 5, sevenBandCheck 0 ⟨15+u.val,by omega⟩ := by decide +kernel

end UnionClosedBoundary.FiniteMask
