import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins120 : ∀ r : Fin 16, (origin (120*16+r.val)).Valid 2 := by decide +kernel
theorem ins121 : ∀ r : Fin 16, (origin (121*16+r.val)).Valid 2 := by decide +kernel
theorem ins122 : ∀ r : Fin 16, (origin (122*16+r.val)).Valid 2 := by decide +kernel
theorem ins123 : ∀ r : Fin 16, (origin (123*16+r.val)).Valid 2 := by decide +kernel
theorem ins124 : ∀ r : Fin 16, (origin (124*16+r.val)).Valid 2 := by decide +kernel
theorem ins125 : ∀ r : Fin 16, (origin (125*16+r.val)).Valid 2 := by decide +kernel
theorem ins126 : ∀ r : Fin 16, (origin (126*16+r.val)).Valid 2 := by decide +kernel
theorem ins127 : ∀ r : Fin 16, (origin (127*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
