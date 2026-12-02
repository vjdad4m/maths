import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp292 : ∀ r : Fin 16, RupLite.checks P (292*16+r.val)=true := by decide +kernel
theorem stp293 : ∀ r : Fin 16, RupLite.checks P (293*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
