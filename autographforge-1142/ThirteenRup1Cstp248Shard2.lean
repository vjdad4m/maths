import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp252 : ∀ r : Fin 16, RupLite.checks P (252*16+r.val)=true := by decide +kernel
theorem stp253 : ∀ r : Fin 16, RupLite.checks P (253*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
