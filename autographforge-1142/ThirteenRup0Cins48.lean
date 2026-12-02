import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins48 : ∀ r : Fin 16, (origin (48*16+r.val)).Valid 0 := by decide +kernel
theorem ins49 : ∀ r : Fin 16, (origin (49*16+r.val)).Valid 0 := by decide +kernel
theorem ins50 : ∀ r : Fin 16, (origin (50*16+r.val)).Valid 0 := by decide +kernel
theorem ins51 : ∀ r : Fin 16, (origin (51*16+r.val)).Valid 0 := by decide +kernel
theorem ins52 : ∀ r : Fin 16, (origin (52*16+r.val)).Valid 0 := by decide +kernel
theorem ins53 : ∀ r : Fin 16, (origin (53*16+r.val)).Valid 0 := by decide +kernel
theorem ins54 : ∀ r : Fin 16, (origin (54*16+r.val)).Valid 0 := by decide +kernel
theorem ins55 : ∀ r : Fin 16, (origin (55*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
