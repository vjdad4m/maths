import CardinalitySevenBandData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 47000
set_option maxHeartbeats 20000000

theorem sevenBandBoard4Part11 : ∀ u : Fin 5, sevenBandCheck 4 ⟨55+u.val,by omega⟩ := by decide +kernel

end UnionClosedBoundary.FiniteMask
