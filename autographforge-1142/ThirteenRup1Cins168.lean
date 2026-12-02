import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins168 : ∀ r : Fin 16, (origin (168*16+r.val)).Valid 1 := by decide +kernel
theorem ins169 : ∀ r : Fin 16, (origin (169*16+r.val)).Valid 1 := by decide +kernel
theorem ins170 : ∀ r : Fin 16, (origin (170*16+r.val)).Valid 1 := by decide +kernel
theorem ins171 : ∀ r : Fin 16, (origin (171*16+r.val)).Valid 1 := by decide +kernel
theorem ins172 : ∀ r : Fin 14, (origin (172*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
