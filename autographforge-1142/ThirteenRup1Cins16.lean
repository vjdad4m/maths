import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins16 : ∀ r : Fin 16, (origin (16*16+r.val)).Valid 1 := by decide +kernel
theorem ins17 : ∀ r : Fin 16, (origin (17*16+r.val)).Valid 1 := by decide +kernel
theorem ins18 : ∀ r : Fin 16, (origin (18*16+r.val)).Valid 1 := by decide +kernel
theorem ins19 : ∀ r : Fin 16, (origin (19*16+r.val)).Valid 1 := by decide +kernel
theorem ins20 : ∀ r : Fin 16, (origin (20*16+r.val)).Valid 1 := by decide +kernel
theorem ins21 : ∀ r : Fin 16, (origin (21*16+r.val)).Valid 1 := by decide +kernel
theorem ins22 : ∀ r : Fin 16, (origin (22*16+r.val)).Valid 1 := by decide +kernel
theorem ins23 : ∀ r : Fin 16, (origin (23*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
