import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins0 : ∀ r : Fin 16, (origin (0*16+r.val)).Valid 2 := by decide +kernel
theorem ins1 : ∀ r : Fin 16, (origin (1*16+r.val)).Valid 2 := by decide +kernel
theorem ins2 : ∀ r : Fin 16, (origin (2*16+r.val)).Valid 2 := by decide +kernel
theorem ins3 : ∀ r : Fin 16, (origin (3*16+r.val)).Valid 2 := by decide +kernel
theorem ins4 : ∀ r : Fin 16, (origin (4*16+r.val)).Valid 2 := by decide +kernel
theorem ins5 : ∀ r : Fin 16, (origin (5*16+r.val)).Valid 2 := by decide +kernel
theorem ins6 : ∀ r : Fin 16, (origin (6*16+r.val)).Valid 2 := by decide +kernel
theorem ins7 : ∀ r : Fin 16, (origin (7*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
