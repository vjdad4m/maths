import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins32 : ∀ r : Fin 16, (origin (32*16+r.val)).Valid 0 := by decide +kernel
theorem ins33 : ∀ r : Fin 16, (origin (33*16+r.val)).Valid 0 := by decide +kernel
theorem ins34 : ∀ r : Fin 16, (origin (34*16+r.val)).Valid 0 := by decide +kernel
theorem ins35 : ∀ r : Fin 16, (origin (35*16+r.val)).Valid 0 := by decide +kernel
theorem ins36 : ∀ r : Fin 16, (origin (36*16+r.val)).Valid 0 := by decide +kernel
theorem ins37 : ∀ r : Fin 16, (origin (37*16+r.val)).Valid 0 := by decide +kernel
theorem ins38 : ∀ r : Fin 16, (origin (38*16+r.val)).Valid 0 := by decide +kernel
theorem ins39 : ∀ r : Fin 16, (origin (39*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
