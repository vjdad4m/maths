import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp516 : ∀ r : Fin 4, RupLite.checks P (516*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
