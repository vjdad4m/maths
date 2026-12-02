import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp490 : ∀ r : Fin 16, RupLite.checks P (490*16+r.val)=true := by decide +kernel
theorem stp491 : ∀ r : Fin 16, RupLite.checks P (491*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
