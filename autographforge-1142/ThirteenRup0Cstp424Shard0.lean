import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp424 : ∀ r : Fin 16, RupLite.checks P (424*16+r.val)=true := by decide +kernel
theorem stp425 : ∀ r : Fin 16, RupLite.checks P (425*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
