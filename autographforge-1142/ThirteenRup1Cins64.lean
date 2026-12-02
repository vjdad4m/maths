import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins64 : ∀ r : Fin 16, (origin (64*16+r.val)).Valid 1 := by decide +kernel
theorem ins65 : ∀ r : Fin 16, (origin (65*16+r.val)).Valid 1 := by decide +kernel
theorem ins66 : ∀ r : Fin 16, (origin (66*16+r.val)).Valid 1 := by decide +kernel
theorem ins67 : ∀ r : Fin 16, (origin (67*16+r.val)).Valid 1 := by decide +kernel
theorem ins68 : ∀ r : Fin 16, (origin (68*16+r.val)).Valid 1 := by decide +kernel
theorem ins69 : ∀ r : Fin 16, (origin (69*16+r.val)).Valid 1 := by decide +kernel
theorem ins70 : ∀ r : Fin 16, (origin (70*16+r.val)).Valid 1 := by decide +kernel
theorem ins71 : ∀ r : Fin 16, (origin (71*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
