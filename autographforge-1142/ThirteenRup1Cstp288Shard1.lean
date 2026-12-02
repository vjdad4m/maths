import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp290 : ∀ r : Fin 16, RupLite.checks P (290*16+r.val)=true := by decide +kernel
theorem stp291 : ∀ r : Fin 16, RupLite.checks P (291*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
