import ThirteenRup1Data

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem stp250 : ∀ r : Fin 16, RupLite.checks P (250*16+r.val)=true := by decide +kernel
theorem stp251 : ∀ r : Fin 16, RupLite.checks P (251*16+r.val)=true := by decide +kernel
end CubicAttachment.ThirteenPort.Normalize.R1
