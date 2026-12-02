import ThirteenRup0Data

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp432 : ∀ r : Fin 16, RupLite.checks P (432*16+r.val)=true := by decide +kernel
theorem stp433 : ∀ r : Fin 16, RupLite.checks P (433*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R0
