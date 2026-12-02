import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp410 : ∀ r : Fin 16, RupLite.checks P (410*16+r.val)=true := by decide +kernel
theorem stp411 : ∀ r : Fin 16, RupLite.checks P (411*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
