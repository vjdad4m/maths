import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins152 : ∀ r : Fin 16, (origin (152*16+r.val)).Valid 2 := by decide +kernel
theorem ins153 : ∀ r : Fin 16, (origin (153*16+r.val)).Valid 2 := by decide +kernel
theorem ins154 : ∀ r : Fin 16, (origin (154*16+r.val)).Valid 2 := by decide +kernel
theorem ins155 : ∀ r : Fin 16, (origin (155*16+r.val)).Valid 2 := by decide +kernel
theorem ins156 : ∀ r : Fin 16, (origin (156*16+r.val)).Valid 2 := by decide +kernel
theorem ins157 : ∀ r : Fin 16, (origin (157*16+r.val)).Valid 2 := by decide +kernel
theorem ins158 : ∀ r : Fin 16, (origin (158*16+r.val)).Valid 2 := by decide +kernel
theorem ins159 : ∀ r : Fin 16, (origin (159*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
