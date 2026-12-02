import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins24 : ∀ r : Fin 16, (origin (24*16+r.val)).Valid 2 := by decide +kernel
theorem ins25 : ∀ r : Fin 16, (origin (25*16+r.val)).Valid 2 := by decide +kernel
theorem ins26 : ∀ r : Fin 16, (origin (26*16+r.val)).Valid 2 := by decide +kernel
theorem ins27 : ∀ r : Fin 16, (origin (27*16+r.val)).Valid 2 := by decide +kernel
theorem ins28 : ∀ r : Fin 16, (origin (28*16+r.val)).Valid 2 := by decide +kernel
theorem ins29 : ∀ r : Fin 16, (origin (29*16+r.val)).Valid 2 := by decide +kernel
theorem ins30 : ∀ r : Fin 16, (origin (30*16+r.val)).Valid 2 := by decide +kernel
theorem ins31 : ∀ r : Fin 16, (origin (31*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
