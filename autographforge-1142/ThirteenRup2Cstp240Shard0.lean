import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp240 : ∀ r : Fin 16, RupLite.checks P (240*16+r.val)=true := by decide +kernel
theorem stp241 : ∀ r : Fin 16, RupLite.checks P (241*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
