import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins40 : ∀ r : Fin 16, (origin (40*16+r.val)).Valid 2 := by decide +kernel
theorem ins41 : ∀ r : Fin 16, (origin (41*16+r.val)).Valid 2 := by decide +kernel
theorem ins42 : ∀ r : Fin 16, (origin (42*16+r.val)).Valid 2 := by decide +kernel
theorem ins43 : ∀ r : Fin 16, (origin (43*16+r.val)).Valid 2 := by decide +kernel
theorem ins44 : ∀ r : Fin 16, (origin (44*16+r.val)).Valid 2 := by decide +kernel
theorem ins45 : ∀ r : Fin 16, (origin (45*16+r.val)).Valid 2 := by decide +kernel
theorem ins46 : ∀ r : Fin 16, (origin (46*16+r.val)).Valid 2 := by decide +kernel
theorem ins47 : ∀ r : Fin 16, (origin (47*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
