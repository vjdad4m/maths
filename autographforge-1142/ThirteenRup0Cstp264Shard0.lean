import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp264 : ∀ r : Fin 16, RupLite.checks P (264*16+r.val)=true := by decide +kernel
theorem stp265 : ∀ r : Fin 16, RupLite.checks P (265*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
