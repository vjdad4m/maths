import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp344 : ∀ r : Fin 16, RupLite.checks P (344*16+r.val)=true := by decide +kernel
theorem stp345 : ∀ r : Fin 16, RupLite.checks P (345*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
