import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp302 : ∀ r : Fin 16, RupLite.checks P (302*16+r.val)=true := by decide +kernel
theorem stp303 : ∀ r : Fin 16, RupLite.checks P (303*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
