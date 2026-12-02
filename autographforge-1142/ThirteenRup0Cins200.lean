import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins200 : ∀ r : Fin 16, (origin (200*16+r.val)).Valid 0 := by decide +kernel
theorem ins201 : ∀ r : Fin 16, (origin (201*16+r.val)).Valid 0 := by decide +kernel
theorem ins202 : ∀ r : Fin 16, (origin (202*16+r.val)).Valid 0 := by decide +kernel
theorem ins203 : ∀ r : Fin 16, (origin (203*16+r.val)).Valid 0 := by decide +kernel
theorem ins204 : ∀ r : Fin 16, (origin (204*16+r.val)).Valid 0 := by decide +kernel
theorem ins205 : ∀ r : Fin 16, (origin (205*16+r.val)).Valid 0 := by decide +kernel
theorem ins206 : ∀ r : Fin 16, (origin (206*16+r.val)).Valid 0 := by decide +kernel
theorem ins207 : ∀ r : Fin 16, (origin (207*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
