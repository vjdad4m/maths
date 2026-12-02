import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins208 : ∀ r : Fin 16, (origin (208*16+r.val)).Valid 0 := by decide +kernel
theorem ins209 : ∀ r : Fin 16, (origin (209*16+r.val)).Valid 0 := by decide +kernel
theorem ins210 : ∀ r : Fin 16, (origin (210*16+r.val)).Valid 0 := by decide +kernel
theorem ins211 : ∀ r : Fin 16, (origin (211*16+r.val)).Valid 0 := by decide +kernel
theorem ins212 : ∀ r : Fin 16, (origin (212*16+r.val)).Valid 0 := by decide +kernel
theorem ins213 : ∀ r : Fin 16, (origin (213*16+r.val)).Valid 0 := by decide +kernel
theorem ins214 : ∀ r : Fin 16, (origin (214*16+r.val)).Valid 0 := by decide +kernel
theorem ins215 : ∀ r : Fin 16, (origin (215*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
