import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp474 : ∀ r : Fin 16, RupLite.checks P (474*16+r.val)=true := by decide +kernel
theorem stp475 : ∀ r : Fin 16, RupLite.checks P (475*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
