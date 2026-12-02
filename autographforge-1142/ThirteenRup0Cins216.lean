import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins216 : ∀ r : Fin 16, (origin (216*16+r.val)).Valid 0 := by decide +kernel
theorem ins217 : ∀ r : Fin 16, (origin (217*16+r.val)).Valid 0 := by decide +kernel
theorem ins218 : ∀ r : Fin 16, (origin (218*16+r.val)).Valid 0 := by decide +kernel
theorem ins219 : ∀ r : Fin 16, (origin (219*16+r.val)).Valid 0 := by decide +kernel
theorem ins220 : ∀ r : Fin 16, (origin (220*16+r.val)).Valid 0 := by decide +kernel
theorem ins221 : ∀ r : Fin 16, (origin (221*16+r.val)).Valid 0 := by decide +kernel
theorem ins222 : ∀ r : Fin 16, (origin (222*16+r.val)).Valid 0 := by decide +kernel
theorem ins223 : ∀ r : Fin 16, (origin (223*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
