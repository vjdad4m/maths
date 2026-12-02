import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp272 : ∀ r : Fin 16, RupLite.checks P (272*16+r.val)=true := by decide +kernel
theorem stp273 : ∀ r : Fin 16, RupLite.checks P (273*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
