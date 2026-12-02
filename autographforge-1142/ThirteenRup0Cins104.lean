import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins104 : ∀ r : Fin 16, (origin (104*16+r.val)).Valid 0 := by decide +kernel
theorem ins105 : ∀ r : Fin 16, (origin (105*16+r.val)).Valid 0 := by decide +kernel
theorem ins106 : ∀ r : Fin 16, (origin (106*16+r.val)).Valid 0 := by decide +kernel
theorem ins107 : ∀ r : Fin 16, (origin (107*16+r.val)).Valid 0 := by decide +kernel
theorem ins108 : ∀ r : Fin 16, (origin (108*16+r.val)).Valid 0 := by decide +kernel
theorem ins109 : ∀ r : Fin 16, (origin (109*16+r.val)).Valid 0 := by decide +kernel
theorem ins110 : ∀ r : Fin 16, (origin (110*16+r.val)).Valid 0 := by decide +kernel
theorem ins111 : ∀ r : Fin 16, (origin (111*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
