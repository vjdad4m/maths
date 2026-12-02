import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins128 : ∀ r : Fin 16, (origin (128*16+r.val)).Valid 2 := by decide +kernel
theorem ins129 : ∀ r : Fin 16, (origin (129*16+r.val)).Valid 2 := by decide +kernel
theorem ins130 : ∀ r : Fin 16, (origin (130*16+r.val)).Valid 2 := by decide +kernel
theorem ins131 : ∀ r : Fin 16, (origin (131*16+r.val)).Valid 2 := by decide +kernel
theorem ins132 : ∀ r : Fin 16, (origin (132*16+r.val)).Valid 2 := by decide +kernel
theorem ins133 : ∀ r : Fin 16, (origin (133*16+r.val)).Valid 2 := by decide +kernel
theorem ins134 : ∀ r : Fin 16, (origin (134*16+r.val)).Valid 2 := by decide +kernel
theorem ins135 : ∀ r : Fin 16, (origin (135*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
