import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins8 : ∀ r : Fin 16, (origin (8*16+r.val)).Valid 1 := by decide +kernel
theorem ins9 : ∀ r : Fin 16, (origin (9*16+r.val)).Valid 1 := by decide +kernel
theorem ins10 : ∀ r : Fin 16, (origin (10*16+r.val)).Valid 1 := by decide +kernel
theorem ins11 : ∀ r : Fin 16, (origin (11*16+r.val)).Valid 1 := by decide +kernel
theorem ins12 : ∀ r : Fin 16, (origin (12*16+r.val)).Valid 1 := by decide +kernel
theorem ins13 : ∀ r : Fin 16, (origin (13*16+r.val)).Valid 1 := by decide +kernel
theorem ins14 : ∀ r : Fin 16, (origin (14*16+r.val)).Valid 1 := by decide +kernel
theorem ins15 : ∀ r : Fin 16, (origin (15*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
