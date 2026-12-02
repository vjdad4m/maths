import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins160 : ∀ r : Fin 16, (origin (160*16+r.val)).Valid 2 := by decide +kernel
theorem ins161 : ∀ r : Fin 16, (origin (161*16+r.val)).Valid 2 := by decide +kernel
theorem ins162 : ∀ r : Fin 16, (origin (162*16+r.val)).Valid 2 := by decide +kernel
theorem ins163 : ∀ r : Fin 16, (origin (163*16+r.val)).Valid 2 := by decide +kernel
theorem ins164 : ∀ r : Fin 5, (origin (164*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
