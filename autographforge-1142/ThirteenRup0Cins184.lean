import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins184 : ∀ r : Fin 16, (origin (184*16+r.val)).Valid 0 := by decide +kernel
theorem ins185 : ∀ r : Fin 16, (origin (185*16+r.val)).Valid 0 := by decide +kernel
theorem ins186 : ∀ r : Fin 16, (origin (186*16+r.val)).Valid 0 := by decide +kernel
theorem ins187 : ∀ r : Fin 16, (origin (187*16+r.val)).Valid 0 := by decide +kernel
theorem ins188 : ∀ r : Fin 16, (origin (188*16+r.val)).Valid 0 := by decide +kernel
theorem ins189 : ∀ r : Fin 16, (origin (189*16+r.val)).Valid 0 := by decide +kernel
theorem ins190 : ∀ r : Fin 16, (origin (190*16+r.val)).Valid 0 := by decide +kernel
theorem ins191 : ∀ r : Fin 16, (origin (191*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
