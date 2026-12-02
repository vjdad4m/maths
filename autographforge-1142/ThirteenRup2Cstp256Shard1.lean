import ThirteenRup2Data

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp258 : ∀ r : Fin 16, RupLite.checks P (258*16+r.val)=true := by decide +kernel
theorem stp259 : ∀ r : Fin 16, RupLite.checks P (259*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R2
