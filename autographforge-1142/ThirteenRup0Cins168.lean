import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins168 : ∀ r : Fin 16, (origin (168*16+r.val)).Valid 0 := by decide +kernel
theorem ins169 : ∀ r : Fin 16, (origin (169*16+r.val)).Valid 0 := by decide +kernel
theorem ins170 : ∀ r : Fin 16, (origin (170*16+r.val)).Valid 0 := by decide +kernel
theorem ins171 : ∀ r : Fin 16, (origin (171*16+r.val)).Valid 0 := by decide +kernel
theorem ins172 : ∀ r : Fin 16, (origin (172*16+r.val)).Valid 0 := by decide +kernel
theorem ins173 : ∀ r : Fin 16, (origin (173*16+r.val)).Valid 0 := by decide +kernel
theorem ins174 : ∀ r : Fin 16, (origin (174*16+r.val)).Valid 0 := by decide +kernel
theorem ins175 : ∀ r : Fin 16, (origin (175*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
