import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins224 : ∀ r : Fin 16, (origin (224*16+r.val)).Valid 0 := by decide +kernel
theorem ins225 : ∀ r : Fin 16, (origin (225*16+r.val)).Valid 0 := by decide +kernel
theorem ins226 : ∀ r : Fin 15, (origin (226*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
