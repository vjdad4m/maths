import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp262 : ∀ r : Fin 16, RupLite.checks P (262*16+r.val)=true := by decide +kernel
theorem stp263 : ∀ r : Fin 16, RupLite.checks P (263*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
