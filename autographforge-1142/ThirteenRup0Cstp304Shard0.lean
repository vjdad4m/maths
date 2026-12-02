import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp304 : ∀ r : Fin 16, RupLite.checks P (304*16+r.val)=true := by decide +kernel
theorem stp305 : ∀ r : Fin 16, RupLite.checks P (305*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
