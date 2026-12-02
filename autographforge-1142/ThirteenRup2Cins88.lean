import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins88 : ∀ r : Fin 16, (origin (88*16+r.val)).Valid 2 := by decide +kernel
theorem ins89 : ∀ r : Fin 16, (origin (89*16+r.val)).Valid 2 := by decide +kernel
theorem ins90 : ∀ r : Fin 16, (origin (90*16+r.val)).Valid 2 := by decide +kernel
theorem ins91 : ∀ r : Fin 16, (origin (91*16+r.val)).Valid 2 := by decide +kernel
theorem ins92 : ∀ r : Fin 16, (origin (92*16+r.val)).Valid 2 := by decide +kernel
theorem ins93 : ∀ r : Fin 16, (origin (93*16+r.val)).Valid 2 := by decide +kernel
theorem ins94 : ∀ r : Fin 16, (origin (94*16+r.val)).Valid 2 := by decide +kernel
theorem ins95 : ∀ r : Fin 16, (origin (95*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
