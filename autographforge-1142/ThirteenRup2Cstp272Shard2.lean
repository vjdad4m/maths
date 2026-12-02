import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp276 : ∀ r : Fin 16, RupLite.checks P (276*16+r.val)=true := by decide +kernel
theorem stp277 : ∀ r : Fin 16, RupLite.checks P (277*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
