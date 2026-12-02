import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins96 : ∀ r : Fin 16, (origin (96*16+r.val)).Valid 1 := by decide +kernel
theorem ins97 : ∀ r : Fin 16, (origin (97*16+r.val)).Valid 1 := by decide +kernel
theorem ins98 : ∀ r : Fin 16, (origin (98*16+r.val)).Valid 1 := by decide +kernel
theorem ins99 : ∀ r : Fin 16, (origin (99*16+r.val)).Valid 1 := by decide +kernel
theorem ins100 : ∀ r : Fin 16, (origin (100*16+r.val)).Valid 1 := by decide +kernel
theorem ins101 : ∀ r : Fin 16, (origin (101*16+r.val)).Valid 1 := by decide +kernel
theorem ins102 : ∀ r : Fin 16, (origin (102*16+r.val)).Valid 1 := by decide +kernel
theorem ins103 : ∀ r : Fin 16, (origin (103*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
