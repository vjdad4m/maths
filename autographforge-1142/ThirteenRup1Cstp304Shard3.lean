import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp310 : ∀ r : Fin 16, RupLite.checks P (310*16+r.val)=true := by decide +kernel
theorem stp311 : ∀ r : Fin 16, RupLite.checks P (311*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
