import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp372 : ∀ r : Fin 16, RupLite.checks P (372*16+r.val)=true := by decide +kernel
theorem stp373 : ∀ r : Fin 16, RupLite.checks P (373*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
