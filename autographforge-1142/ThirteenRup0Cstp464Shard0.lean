import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp464 : ∀ r : Fin 16, RupLite.checks P (464*16+r.val)=true := by decide +kernel
theorem stp465 : ∀ r : Fin 16, RupLite.checks P (465*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
