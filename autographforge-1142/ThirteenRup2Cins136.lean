import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins136 : ∀ r : Fin 16, (origin (136*16+r.val)).Valid 2 := by decide +kernel
theorem ins137 : ∀ r : Fin 16, (origin (137*16+r.val)).Valid 2 := by decide +kernel
theorem ins138 : ∀ r : Fin 16, (origin (138*16+r.val)).Valid 2 := by decide +kernel
theorem ins139 : ∀ r : Fin 16, (origin (139*16+r.val)).Valid 2 := by decide +kernel
theorem ins140 : ∀ r : Fin 16, (origin (140*16+r.val)).Valid 2 := by decide +kernel
theorem ins141 : ∀ r : Fin 16, (origin (141*16+r.val)).Valid 2 := by decide +kernel
theorem ins142 : ∀ r : Fin 16, (origin (142*16+r.val)).Valid 2 := by decide +kernel
theorem ins143 : ∀ r : Fin 16, (origin (143*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
