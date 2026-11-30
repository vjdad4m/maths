import CardinalitySevenBandData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 48000
set_option maxHeartbeats 23000000
set_option synthInstance.maxSize 256

theorem sevenBandBoard28 : ∀ b : Fin 65,
    sevenBandCheck 28 b := by decide +kernel

end UnionClosedBoundary.FiniteMask
