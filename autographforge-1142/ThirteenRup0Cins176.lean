import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins176 : ∀ r : Fin 16, (origin (176*16+r.val)).Valid 0 := by decide +kernel
theorem ins177 : ∀ r : Fin 16, (origin (177*16+r.val)).Valid 0 := by decide +kernel
theorem ins178 : ∀ r : Fin 16, (origin (178*16+r.val)).Valid 0 := by decide +kernel
theorem ins179 : ∀ r : Fin 16, (origin (179*16+r.val)).Valid 0 := by decide +kernel
theorem ins180 : ∀ r : Fin 16, (origin (180*16+r.val)).Valid 0 := by decide +kernel
theorem ins181 : ∀ r : Fin 16, (origin (181*16+r.val)).Valid 0 := by decide +kernel
theorem ins182 : ∀ r : Fin 16, (origin (182*16+r.val)).Valid 0 := by decide +kernel
theorem ins183 : ∀ r : Fin 16, (origin (183*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
