import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp282 : ∀ r : Fin 16, RupLite.checks P (282*16+r.val)=true := by decide +kernel
theorem stp283 : ∀ r : Fin 16, RupLite.checks P (283*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
