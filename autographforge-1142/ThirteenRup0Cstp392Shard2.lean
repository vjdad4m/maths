import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp396 : ∀ r : Fin 16, RupLite.checks P (396*16+r.val)=true := by decide +kernel
theorem stp397 : ∀ r : Fin 16, RupLite.checks P (397*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
