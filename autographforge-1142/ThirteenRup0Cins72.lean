import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins72 : ∀ r : Fin 16, (origin (72*16+r.val)).Valid 0 := by decide +kernel
theorem ins73 : ∀ r : Fin 16, (origin (73*16+r.val)).Valid 0 := by decide +kernel
theorem ins74 : ∀ r : Fin 16, (origin (74*16+r.val)).Valid 0 := by decide +kernel
theorem ins75 : ∀ r : Fin 16, (origin (75*16+r.val)).Valid 0 := by decide +kernel
theorem ins76 : ∀ r : Fin 16, (origin (76*16+r.val)).Valid 0 := by decide +kernel
theorem ins77 : ∀ r : Fin 16, (origin (77*16+r.val)).Valid 0 := by decide +kernel
theorem ins78 : ∀ r : Fin 16, (origin (78*16+r.val)).Valid 0 := by decide +kernel
theorem ins79 : ∀ r : Fin 16, (origin (79*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
