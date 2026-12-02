import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins144 : ∀ r : Fin 16, (origin (144*16+r.val)).Valid 2 := by decide +kernel
theorem ins145 : ∀ r : Fin 16, (origin (145*16+r.val)).Valid 2 := by decide +kernel
theorem ins146 : ∀ r : Fin 16, (origin (146*16+r.val)).Valid 2 := by decide +kernel
theorem ins147 : ∀ r : Fin 16, (origin (147*16+r.val)).Valid 2 := by decide +kernel
theorem ins148 : ∀ r : Fin 16, (origin (148*16+r.val)).Valid 2 := by decide +kernel
theorem ins149 : ∀ r : Fin 16, (origin (149*16+r.val)).Valid 2 := by decide +kernel
theorem ins150 : ∀ r : Fin 16, (origin (150*16+r.val)).Valid 2 := by decide +kernel
theorem ins151 : ∀ r : Fin 16, (origin (151*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
